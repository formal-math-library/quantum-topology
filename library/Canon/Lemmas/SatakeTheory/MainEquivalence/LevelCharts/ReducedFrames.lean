import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.AffineElements
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FrameFunctors

/-!
# Level frames over bases of two bundles

The level frames of higher order that give the same bases of the sections on the zeros of the
coordinate and of the root are the points of an affine space.

## Main result

* `SatakeTheory.MainEquivalence.hasUniversalPoints_reduceFrames`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation SatakeTheory.Transforms

namespace SatakeTheory.MainEquivalence

section Sections

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n N ℓ : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R}

variable (T c N) in
/-- Restriction of sections on the zeros of a power of the coordinate to the zeros of the
coordinate. -/
private abbrev reduce : EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)}) →ₗ[R ⊗[k] C.A₀]
    EvalModule T.P₀ c (Ideal.span {C.t ^ 1}) :=
  EvalModule.factor T.P₀ c (Ideal.span_singleton_le_span_singleton.2
    (pow_dvd_pow _ (Nat.le_add_left 1 N)))

private theorem reduce_surjective : Function.Surjective (reduce N c T) := fun x => by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ x
  exact ⟨EvalModule.mk _ _ _ v, rfl⟩

private theorem reduce_eq_zero_iff {x : EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)})} :
    reduce N c T x = 0 ↔ ∃ y, ((1 : R) ⊗ₜ[k] C.t) • y = x := by
  constructor
  · obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ x
    intro h
    obtain ⟨w, hw⟩ := EvalModule.mk_span_singleton_eq_zero.1
      (show EvalModule.mk T.P₀ c (Ideal.span {C.t ^ 1}) v = 0 from h)
    rw [pow_one] at hw
    exact ⟨EvalModule.mk _ _ _ w, by rw [← map_smul, hw]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := EvalModule.mk_surjective _ _ _ y
    exact EvalModule.mk_span_singleton_eq_zero.2 ⟨w, by rw [pow_one]; rfl⟩

private theorem reduce_add_sum (x : EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)}))
    (s : Fin N × Fin ℓ → R) (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)})) :
    reduce N c T (x + ∑ p, s p • ((1 : R) ⊗ₜ[k] C.t ^ (p.1 + 1 : ℕ)) • φ p.2) =
      reduce N c T x := by
  rw [map_add, map_sum, Finset.sum_eq_zero fun p _ => reduce_eq_zero_iff.2
    ⟨s p • ((1 : R) ⊗ₜ[k] C.t ^ (p.1 : ℕ)) • φ p.2, ?_⟩, add_zero]
  rw [smul_comm, smul_smul _ _ (φ p.2), ← pow_succ']

/-- Sections whose values on the zeros of the coordinate span are a level frame. -/
private theorem isLevelFrame_of_reduce (hc : FDComod.IsComatrix (k := k) c)
    {φ : Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t})) →
      EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)})}
    (h : ∀ x, ∃ a : _ → R, ∑ j, a j • reduce N c T (φ j) = x) : IsLevelFrame T φ := by
  refine isLevelFrame_of_forall_exists hc fun x => ?_
  obtain ⟨a, ha⟩ := h (reduce N c T x)
  obtain ⟨y, hy⟩ := reduce_eq_zero_iff.1 (show reduce N c T (x - ∑ j, a j • φ j) = 0 by
    rw [map_sub, map_sum, ← ha, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => (LinearMap.map_smul_of_tower _ _ _).symm)
  exact ⟨a, y, by rw [hy, add_sub_cancel]⟩

/-- Sections that vanish on the zeros of the coordinate, in a level frame. -/
private theorem existsUnique_sum_eq {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)})}
    (hφ : IsLevelFrame T φ) {x : EvalModule T.P₀ c (Ideal.span {C.t ^ (N + 1)})}
    (hx : reduce N c T x = 0) : ∃! s : Fin N × Fin ℓ → R,
      ∑ p, s p • ((1 : R) ⊗ₜ[k] C.t ^ (p.1 + 1 : ℕ)) • φ p.2 = x := by
  obtain ⟨b, hb⟩ := hφ
  have h1 (p : Fin N × Fin ℓ) :
      ((1 : R) ⊗ₜ[k] C.t ^ (p.1 + 1 : ℕ)) • φ p.2 = b (p.1.succ, p.2) := by
    rw [hb, Fin.val_succ]
  simp only [h1]
  refine existsUnique_of_exists_of_unique ?_ fun s s' h h' => ?_
  · obtain ⟨y, rfl⟩ := reduce_eq_zero_iff.1 hx
    have h2 (i) : ((1 : R) ⊗ₜ[k] C.t) • b i = ((1 : R) ⊗ₜ[k] C.t ^ (i.1 + 1 : ℕ)) • φ i.2 := by
      rw [hb, smul_smul, ← pow_succ']
    have h3 (l) : ((1 : R) ⊗ₜ[k] C.t ^ (N + 1)) • φ l = 0 := by
      obtain ⟨v, hv⟩ := EvalModule.mk_surjective _ _ _ (φ l)
      rw [← hv, ← map_smul]
      exact EvalModule.mk_span_singleton_eq_zero.2 ⟨v, by simp⟩
    refine ⟨fun p => b.repr y (p.1.castSucc, p.2), ?_⟩
    conv_rhs => rw [← b.sum_repr y, Finset.smul_sum]
    simp only [smul_comm ((1 : R) ⊗ₜ[k] C.t), h2, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
      Fin.val_last, h3, smul_zero, Finset.sum_const_zero, add_zero, ← h1, Fin.val_castSucc]
  · have h2 := b.linearIndependent.comp (fun p : Fin N × Fin ℓ => (p.1.succ, p.2)) fun p q h => by
      simpa [Prod.ext_iff] using h
    exact linearIndependent_iff_injective_fintypeLinearCombination.1 h2 (h.trans h'.symm)

end Sections

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n N : ℕ} [IsAlgClosed k]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- A level frame changed by sections that vanish on the zeros of the coordinate. -/
private def changeFrame (hc : FDComod.IsComatrix (k := k) c) {z : SquareRootPoint L}
    (e : LevelFrame C L c (N + 1) z)
    (s : Fin (levelRank n C) × Fin N × Fin (levelRank n C) → z.point.algebra) :
    LevelFrame C L c (N + 1) z where
  frame j := e.frame j + ∑ p, s (j, p) •
    ((1 : z.point.algebra) ⊗ₜ[k] C.toTwoChartCurve.t ^ (p.1 + 1 : ℕ)) • e.frame p.2
  generator := e.generator
  isLevelFrame := isLevelFrame_of_reduce hc fun x => by
    obtain ⟨a, ha⟩ := ((reduceFrames C hc L N).app z e).1.2.2 x
    refine ⟨a, Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ha⟩
    rw [reduce_add_sum]
    rfl
  span_generator := e.span_generator

variable (C) (hc : FDComod.IsComatrix (k := k) c) (L)

/-- **Level frames that give the same bases** form an affine space. -/
theorem hasUniversalPoints_reduceFrames (N : ℕ) :
    HasUniversalPoints (polynomialMaps k) (elementsMap (reduceFrames C hc L N)) := by
  refine hasUniversalPoints_elementsMap (reduceFrames C hc L N)
    (J := Fin (levelRank n C) × Fin N × Fin (levelRank n C)) (fun z => changeFrame hc)
    (fun g e s => LevelFrame.ext (funext fun j => ?_) rfl)
    (fun (z : SquareRootPoint L) ⟨b, δ⟩ => ?_)
    (fun z e s => Prod.ext (Subtype.ext (funext fun j => reduce_add_sum _ _ _)) rfl)
    fun z e e' h => ?_
  · refine (map_add _ _ _).trans (congrArg (_ + ·) ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun p _ => ?_)))
    refine (map_smulₛₗ _ _ _).trans (congrArg (_ • ·) ((EvalModule.map_smul _ _ _).trans ?_))
    rw [map_pow, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · choose φ hφ using fun j => reduce_surjective (N := N) (b.1 j)
    refine ⟨⟨φ, δ.1 0, isLevelFrame_of_reduce hc fun x => ?_, eq_top_iff.2 fun x _ => ?_⟩,
      Prod.ext (Subtype.ext (funext hφ))
        (Subtype.ext (funext fun i => congrArg δ.1 (Subsingleton.elim 0 i)))⟩
    · obtain ⟨(a : _ → z.point.algebra), ha⟩ := b.2.2 x
      exact ⟨a, (Finset.sum_congr rfl fun j _ => congrArg (a j • ·) (hφ j)).trans ha⟩
    · obtain ⟨a, rfl⟩ := δ.2.2 x
      exact Submodule.mem_span_singleton.2 ⟨a 0, (Fin.sum_univ_one fun i => a i • δ.1 i).symm⟩
  · choose t ht hu using fun j => existsUnique_sum_eq e.isLevelFrame (x := e'.frame j - e.frame j)
      (by
        rw [map_sub, sub_eq_zero]
        exact (congrFun (congrArg (fun x => x.1.1) h) j).symm)
    refine ⟨fun p => t p.1 p.2, LevelFrame.ext (funext fun j => ?_)
      (congrFun (congrArg (fun x => x.2.1) h) 0), fun s hs => funext fun p => ?_⟩
    · exact (congrArg (e.frame j + ·) (ht j)).trans (add_sub_cancel _ _)
    · exact congrFun (hu p.1 (fun q => s (p.1, q))
        (eq_sub_of_add_eq' (congrFun (congrArg LevelFrame.frame hs) p.1))) p.2

end SatakeTheory.MainEquivalence

end
