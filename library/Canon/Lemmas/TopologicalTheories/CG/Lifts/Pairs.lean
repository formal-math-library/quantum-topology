/-
The lifts of both halves of the classes of a solution to a covering with commutative group.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.ClassesSignature
import Canon.Lemmas.Supplements.CassonGordon.InteriorLift
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.LagrangianTower

/-!
# The lifted pairs of a solution

Let the interior of an `(m/2)`-solution, `m ≥ 2`, lie openly in the base of a covering with
commutative group.  The generators of the Lagrangian and their duals lift to cycles of this
covering, with dual cocycles of compact support.  A dual cocycle of the Lagrangian or of its duals
is a unit at the partner itself and zero at the translates of the other classes, as far as one of
the two classes belongs to the Lagrangian, and the cocycles of the Lagrangian are orthogonal to all
translates of each other.

## Main results

* `FarTopology.CG.exists_lifted_pairs`: the cycles and the cocycles.
-/

open AlgebraicTopology CategoryTheory Supplements Set SingularHomology MixedLemmas TopManifold
open MixedLemmas.HalfSolvable Topology
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]

/-- **The lifted pairs of a solution.** -/
theorem exists_lifted_pairs [ConnectedSpace M] [CompactSpace M] {m : ℕ} (hm : 2 ≤ m) {i : C(M, W)}
    (hi : IsSolution m i) {W₁ : Type} [TopologicalSpace W₁] [T2Space W₁]
    (f : C(↥(manifoldInterior 4 W), W₁)) (hf : IsOpenEmbedding f) {E : Type} [TopologicalSpace E]
    {D : Type} [CommGroup D] [MulAction D E] [ContinuousConstSMul D E] {q : C(E, W₁)}
    (hq : IsQuotientCoveringMap q D) :
    ∃ (k : ℕ) (z : Fin k ⊕ Fin k → singularChain E 2)
      (ζ : Fin k ⊕ Fin k → singularCochain E ℤ 2),
      Nonempty (Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))) ∧
      (∀ x, singularChainBoundary E 2 (z x) = 0) ∧
      (∀ x, singularCoboundary ℤ E ℤ 2 (ζ x) = 0 ∧
        ∃ K, IsCompact K ∧ K ⊆ q ⁻¹' range f ∧ IsVanishingOn (ζ x) Kᶜ) ∧
      (∀ x y (δ : D), x.isLeft ∨ y.isLeft → ¬(δ = 1 ∧ y = x.swap) →
        linearCombination ℤ (ζ x) (translate δ 2 (z y)) = 0) ∧
      (∀ x, IsUnit (linearCombination ℤ (ζ x) (z x.swap))) ∧
      ∀ (O : singularChain E 4 → E → Prop), IsOrientation O → ∀ s t (δ : D),
        Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2
          ((Homeomorph.smul δ : E ≃ₜ E) : C(E, E)) (ratCochain (ζ (.inl s))))
          (ratCochain (ζ (.inl t))) = 0 := by
  classical
  have hW := hi.1.1.1
  have := hi.1.1.2.1
  have := hi.1.2.1
  have : T2Space E := hq.isCoveringMap.t2Space
  obtain ⟨oW⟩ := hi.1.1.2.2.1
  have := Rho.pathConnectedSpace_manifoldInterior hi.1
  obtain ⟨w⟩ := (inferInstance : Nonempty ↥(manifoldInterior 4 W))
  -- the classes in the covering of the commutator subgroup
  obtain ⟨_, E₁, _, _, r, p, e, -, o, he, -, _, -, hps, hp, -, hpN, -, -⟩ :=
    exists_tower hW oW (le_refl 1) w.1
  obtain ⟨k, l, d, hll, hld, -, -, hk⟩ := (hasDualClasses_of_isSolution hi).exists_piece
    (V := W) hW hW (f := .id W) hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (fun v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ (by omega)))
    (fun v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ (by omega)))
    (r := .id E₁) (q := p) hp (.of_comp hps) hp
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hp.isCoveringMap hpN g)
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hp.isCoveringMap hpN g) o o
  -- the lift of its interior
  have hint := manifoldInterior_eq_preimage (n := 4) hp.isCoveringMap.isLocalHomeomorph
  have hbase : r e ∈ manifoldInterior 4 E₁ :=
    hint.ge (show p (r e) ∈ manifoldInterior 4 W from he ▸ w.2)
  obtain ⟨t, ht⟩ := hq.surjective (f (onInterior hp.isCoveringMap.isLocalHomeomorph ⟨r e, hbase⟩))
  obtain ⟨J, -, hJ, -⟩ := exists_interior_lift hi.1 hp.isCoveringMap (e := ⟨r e, hbase⟩) hpN f hq ht
  have hE : IsTopologicalManifold (2 + 2) E₁ :=
    isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap
  choose c hc hcx using fun s : Fin k ⊕ Fin k => exists_interior_chainClass_eq hE (Sum.elim l d s)
  choose ζ A hA hζ hζv using fun s =>
    exists_liftCocycle hW hp o hf hq.isCoveringMap.isLocalHomeomorph hJ (hc s)
  have hnum : ∀ s t : Fin k ⊕ Fin k, s.isLeft ∨ t.isLeft → ∀ τ : deckTransformations p,
      IsIntersectionNumber o (interiorClass (c s)) (integralH2Map (τ.1 : C(E₁, E₁))
        (interiorClass (c t))) (if τ = 1 then if t = s.swap then 1 else 0 else 0) := by
    have hl : ∀ i j (τ : deckTransformations p), IsIntersectionNumber o (l i)
        (integralH2Map (τ.1 : C(E₁, E₁)) (d j)) (if τ = 1 then if j = i then 1 else 0 else 0) :=
      fun i j τ => by
        have h := hld i j τ
        rw [integralH2Map, TopCat.ofHom_id, CategoryTheory.Functor.map_id] at h
        rw [if_congr and_comm rfl rfl, ite_and, if_congr (eq_comm (a := i)) rfl rfl] at h
        exact h
    intro s t h τ
    have hcx' : ∀ s, interiorClass (c s) = Sum.elim l d s := hcx
    rw [hcx', hcx']
    rcases s with i | i <;> rcases t with j | j
    · simpa using hll i j τ
    · simpa using hl i j τ
    · simpa [eq_comm (a := i)] using isIntersectionNumber_swap hW hp (hl j i) τ
    · simp at h
  have hK : ∀ δ : D, q.comp (((Homeomorph.smul δ : E ≃ₜ E) : C(E, E)).comp J) =
      f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph) := fun δ => by
    rw [← hJ]
    exact ContinuousMap.ext fun x => hq.map_smul δ
  have hKJ : ∀ δ : D, ((Homeomorph.smul δ : E ≃ₜ E) : C(E, E)).comp J = J ↔ δ = 1 := fun δ => by
    refine ⟨fun h => ?_, fun h => h ▸ ContinuousMap.ext fun x => one_smul D (J x)⟩
    obtain ⟨U, hU, hd⟩ := hq.disjoint (J ⟨r e, hbase⟩)
    exact hd δ ⟨_, ⟨_, mem_of_mem_nhds hU, DFunLike.congr_fun h _⟩, mem_of_mem_nhds hU⟩
  have hval : ∀ (s t : Fin k ⊕ Fin k) (δ : D), s.isLeft ∨ t.isLeft → linearCombination ℤ (ζ s)
      (translate δ 2 (singularChainPush 2 J (c t))) = if δ = 1 ∧ t = s.swap then 1 else 0 :=
    fun s t δ h => by
    rw [translate, ← singularChainPush_comp, hζv s _ (hK δ) _ (hc t) _ (hnum s t h)]
    simp only [hKJ, ite_and]
  refine ⟨k, fun s => singularChainPush 2 J (c s), ζ, nonempty_basis_of_isSolution hi hk,
    fun s => (hζ s).singularChainBoundary_eq_zero,
    fun s => ⟨(hζ s).singularCoboundary_eq_zero, A s, (hζ s).isCompact, (hA s).trans ?_,
      (hζ s).isVanishingOn⟩,
    fun s t δ h h' => (hval s t δ h).trans (if_neg h'), fun s => ?_, fun O hO s t δ => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (DFunLike.congr_fun hJ x).symm⟩
  · rw [hζv s J hJ _ (hc s.swap) _ (hnum s s.swap (by cases s <;> simp)), if_pos rfl, if_pos rfl]
    exact isUnit_one
  · obtain ⟨u, hu⟩ := (hζ (.inl t)).exists_cupPairing_eq O hO
    rw [hu, linearCombination_singularCochainMap_eq, linearCombination_ratCochain]
    · have h := hval (.inl s) (.inl t) δ (Or.inl rfl)
      rw [if_neg fun h => Sum.inl_ne_inr h.2] at h
      rw [show singularChainPush 2 _ _ = translate δ 2 (singularChainPush 2 J (c (.inl t))) from
        rfl, h, Int.cast_zero, mul_zero]
    · rw [← singularCochainMap_singularCoboundary, ← ratCochain_singularCoboundary,
        (hζ (.inl s)).singularCoboundary_eq_zero]
      exact funext fun _ => Int.cast_zero

end FarTopology.CG

end
