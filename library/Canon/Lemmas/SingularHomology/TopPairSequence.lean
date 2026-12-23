import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Order.IntermediateValue

/-!
# The sequence of singular chain complexes of a pair

For a pair of spaces `P = (X, A)` in Mathlib's category `TopPair`, the singular chains form a short
exact sequence `0 → C(A) → C(X) → C(X, A) → 0` of chain complexes, with `C(X, A)` the cokernel
`TopPair.singularChainComplex`.  This file records what Mathlib's homology sequence says about the
connecting map of that sequence, without naming any definition of "the connecting homomorphism of
a pair".

## Main results

* `TopPair.chainSequence_shortExact`: the sequence is short exact.
* `TopPair.chainSequence_δ_class`: the connecting map sends the class of a chain `α` of `X` whose
  boundary is a chain `β` of `A` to the class of `β`.
* `TopPair.exists_chain_of_relativeClass`: every relative class has such a representative.
* `TopPair.chainSequence_δ_eq_zero_iff`, `TopPair.chainSequence_homologyMap_eq_zero_iff`:
  exactness at `H_{n+1}(X, A)` and at `H_n(A)`, on elements.
* `TopPair.chainSequence_δ_eq_zero_of_retraction`: the connecting map vanishes for a retract.
* `TopPair.chainSequence_δ_naturality`: naturality for maps of pairs.
* `TopPair.chainSequence_δ_ne_zero_of_not_joined`, `TopPair.chainSequence_δ_interval_ne_zero`:
  the connecting map `H_1(X, A) → H_0(A)` is not zero when `X` is path-connected and `A` is not,
  for instance for `([-1, 1], {-1, 1})`.
* `TopPair.chainSequence_δ_eq_zero_of_neg_formula`: over `ℚ`, the negative of a nonzero
  connecting map does not satisfy the formula `∂[α] = [∂α]`.
-/

universe u

noncomputable section

open CategoryTheory Limits

namespace TopPair

variable (R : Type u) [CommRing R] (P : TopPair.{u})

/-- The sequence of singular chain complexes `C(A) ⟶ C(X) ⟶ C(X, A)` of a pair. -/
abbrev chainSequence : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map))

/-- The sequence `0 → C(A) → C(X) → C(X, A) → 0` of a pair is short exact. -/
theorem chainSequence_shortExact : (chainSequence R P).ShortExact :=
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance

/-- The connecting map on representatives: if `α` is a chain of `X` in degree `n + 1` whose
boundary is (the image of) a chain `β` of `A`, then the image of `α` in `C(X, A)` is a cycle `a`,
the chain `β` is a cycle `b`, and the connecting map sends the class of `a` to the class of `b`. -/
theorem chainSequence_δ_class (n : ℕ)
    (α : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1))
    (β : ((TopCat.singularChainComplex R).obj P.snd).X n)
    (h : (((TopCat.singularChainComplex R).map P.map).f n).hom β =
      (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α) :
    ∃ (a : (P.singularChainComplex R).cycles (n + 1))
      (b : ((TopCat.singularChainComplex R).obj P.snd).cycles n),
      ((P.singularChainComplex R).iCycles (n + 1)).hom a =
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α ∧
      (((TopCat.singularChainComplex R).obj P.snd).iCycles n).hom b = β ∧
      ((chainSequence_shortExact R P).δ (n + 1) n rfl).hom
          (((P.singularChainComplex R).homologyπ (n + 1)).hom a) =
        (((TopCat.singularChainComplex R).obj P.snd).homologyπ n).hom b := by
  have hS := chainSequence_shortExact R P
  have hx₃ : ((forget₂ (ModuleCat.{u} R) Ab).map ((chainSequence R P).X₃.d (n + 1) n))
      (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α) = 0 := by
    have h1 : (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1) ≫
        (chainSequence R P).X₃.d (n + 1) n =
        ((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n ≫
          (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n :=
      (cokernel.π ((TopCat.singularChainComplex R).map P.map)).comm (n + 1) n
    have h2 : ((TopCat.singularChainComplex R).map P.map).f n ≫
        (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n = 0 := by
      rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
    have e1 := congrArg (fun f => f.hom α) h1
    have e2 := congrArg (fun f => f.hom β) h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
    change ((chainSequence R P).X₃.d (n + 1) n).hom _ = 0
    rw [e1, ← h, e2]
    rfl
  have key := hS.δ_apply (n + 1) n rfl
    (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α) hx₃ α rfl β h
    ((ComplexShape.down ℕ).next n) rfl
  refine ⟨_, _, ?_, ?_, key⟩
  · exact HomologicalComplex.i_cyclesMk (C := ModuleCat.{u} R) (chainSequence R P).X₃ _ _ _ _
  · exact HomologicalComplex.i_cyclesMk (C := ModuleCat.{u} R) (chainSequence R P).X₁ _ _ _ _

/-- Every class of `H_{n+1}(X, A)` is the class of the image of a chain `α` of `X` whose boundary
is a chain `β` of `A`. -/
theorem exists_chain_of_relativeClass (n : ℕ) (c : P.singularHomology R (n + 1)) :
    ∃ (α : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1))
      (β : ((TopCat.singularChainComplex R).obj P.snd).X n)
      (a : (P.singularChainComplex R).cycles (n + 1)),
      (((TopCat.singularChainComplex R).map P.map).f n).hom β =
        (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α ∧
      ((P.singularChainComplex R).iCycles (n + 1)).hom a =
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α ∧
      ((P.singularChainComplex R).homologyπ (n + 1)).hom a = c := by
  have hS := chainSequence_shortExact R P
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((P.singularChainComplex R).homologyπ (n + 1))) c
  have hS1 := hS.map_of_exact
    (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) (n + 1))
  have hS0 := hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) n)
  obtain ⟨α, hα⟩ : ∃ α : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1),
      ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α =
        ((P.singularChainComplex R).iCycles (n + 1)).hom a :=
    hS1.moduleCat_surjective_g (((P.singularChainComplex R).iCycles (n + 1)).hom a)
  have h1 : (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1) ≫
      (P.singularChainComplex R).d (n + 1) n =
      ((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n ≫
        (cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n :=
    (cokernel.π ((TopCat.singularChainComplex R).map P.map)).comm (n + 1) n
  have e1 : ((P.singularChainComplex R).d (n + 1) n).hom
      (((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α) =
      ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f n).hom
        ((((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α) :=
    congrArg (fun f => f.hom α) h1
  have e2 : ((P.singularChainComplex R).d (n + 1) n).hom
      (((P.singularChainComplex R).iCycles (n + 1)).hom a) = 0 :=
    congrArg (fun f => f.hom a) ((P.singularChainComplex R).iCycles_d (n + 1) n)
  rw [hα, e2] at e1
  obtain ⟨β, hβ⟩ : ∃ β : ((TopCat.singularChainComplex R).obj P.snd).X n,
      (((TopCat.singularChainComplex R).map P.map).f n).hom β =
        (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α :=
    (ShortComplex.moduleCat_exact_iff _).1 hS0.exact
      ((((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α) e1.symm
  exact ⟨α, β, a, hβ, hα.symm, rfl⟩

/-- No `R`-linear map `R^{(J)} → R` is injective when `J` has two distinct elements and `R` is a
nontrivial commutative ring. -/
theorem not_mono_of_sigma_two [Nontrivial R] {J : Type u} {a b : J} (hab : a ≠ b)
    (g : (∐ fun _ : J => ModuleCat.of R R) ⟶ ModuleCat.of R R) : ¬ Mono g := by
  classical
  intro hg
  have hlin : ∀ (u : ModuleCat.of R R ⟶ ModuleCat.of R R) (x : R), u.hom x = x * u.hom 1 :=
    fun u x => by rw [← smul_eq_mul x (u.hom 1), ← map_smul, smul_eq_mul, mul_one]
  have comm : ∀ u v : ModuleCat.of R R ⟶ ModuleCat.of R R, u ≫ v = v ≫ u := fun u v =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [hlin v (u.hom x), hlin u (v.hom x), hlin u x, hlin v x]
      ring)
  have key : (Sigma.ι (fun _ : J => ModuleCat.of R R) b ≫ g) ≫
      Sigma.ι (fun _ : J => ModuleCat.of R R) a =
      (Sigma.ι (fun _ : J => ModuleCat.of R R) a ≫ g) ≫
        Sigma.ι (fun _ : J => ModuleCat.of R R) b := by
    rw [← cancel_mono g]
    simpa only [Category.assoc] using
      comm (Sigma.ι (fun _ : J => ModuleCat.of R R) b ≫ g)
        (Sigma.ι (fun _ : J => ModuleCat.of R R) a ≫ g)
  let p : J → ((∐ fun _ : J => ModuleCat.of R R) ⟶ ModuleCat.of R R) := fun c =>
    Sigma.desc fun j => if j = c then 𝟙 _ else 0
  have hιa : Sigma.ι (fun _ : J => ModuleCat.of R R) a ≫ p a = 𝟙 _ := by simp [p]
  have hιab : Sigma.ι (fun _ : J => ModuleCat.of R R) a ≫ p b = 0 := by simp [p, hab]
  have hιb : Sigma.ι (fun _ : J => ModuleCat.of R R) b ≫ p b = 𝟙 _ := by simp [p]
  have h1 : Sigma.ι (fun _ : J => ModuleCat.of R R) a ≫ g = 0 := by
    have := congrArg (· ≫ p b) key
    simp only [Category.assoc, hιab, hιb, comp_zero, Category.comp_id] at this
    exact this.symm
  have h2 : Sigma.ι (fun _ : J => ModuleCat.of R R) a = 0 :=
    (cancel_mono g).1 (by rw [h1, zero_comp])
  have h3 : 𝟙 (ModuleCat.of R R) = 0 := by rw [← hιa, h2, zero_comp]
  have := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom 1) h3
  simp at this

/-- If the total space of a pair is path-connected and two points of the subspace are not joined
by a path inside it, then the connecting map `H_1(X, A) → H_0(A)` of the sequence of the pair is
not zero (over a nontrivial commutative ring). -/
theorem chainSequence_δ_ne_zero_of_not_joined [Nontrivial R] [PathConnectedSpace P.fst]
    (a b : P.snd) (hab : ¬ Joined a b) :
    (chainSequence_shortExact R P).δ (0 + 1) 0 rfl ≠ 0 := by
  intro hδ
  have hS := chainSequence_shortExact R P
  have hmono :
      Mono (HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map P.map) 0) :=
    (hS.homology_exact₁ (0 + 1) 0 rfl).mono_g hδ
  have hab' : ZerothHomotopy.mk a ≠ ZerothHomotopy.mk b := fun h => hab (Quotient.exact h)
  have hε : IsIso (TopCat.singularHomology₀ε P.fst (ModuleCat.of R R)) := inferInstance
  exact not_mono_of_sigma_two R hab'
    ((TopCat.singularHomology₀Iso P.snd (ModuleCat.of R R)).inv ≫
      HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map P.map) 0 ≫
      TopCat.singularHomology₀ε P.fst (ModuleCat.of R R))
      (@mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_inv _)) _
        (@mono_comp _ _ _ _ _ _ hmono _ (@IsIso.mono_of_iso _ _ _ _ _ hε)))

/-- The end points `-1` and `1` are not joined by a path inside `{-1, 1} ⊆ [-1, 1]`. -/
theorem not_joined_endpoints :
    ¬ Joined (⟨⟨-1, by norm_num⟩, Or.inl rfl⟩ :
        ({x | x.1 = -1 ∨ x.1 = 1} : Set (Set.Icc (-1 : ℝ) 1)))
      ⟨⟨1, by norm_num⟩, Or.inr rfl⟩ := by
  rintro ⟨γ⟩
  have hc : Continuous fun t => ((γ t).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc (show (0 : ℝ) ∈ Set.Icc _ _ by
    simp only [γ.source, γ.target]; norm_num)
  have ht' : ((γ t).1 : ℝ) = 0 := ht
  have h := (γ t).2
  simp only [Set.mem_ofPred_eq, ht'] at h
  norm_num at h

/-- For the pair `([-1, 1], {-1, 1})` the connecting map `H_1(X, A) → H_0(A)` is not zero. -/
theorem chainSequence_δ_interval_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    (chainSequence_shortExact R
      (TopPair.ofSubset (X := TopCat.of (Set.Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1})).δ
        (0 + 1) 0 rfl ≠ 0 := by
  have : PathConnectedSpace (Set.Icc (-1 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (-1 : ℝ) 1).isPathConnected (Set.nonempty_Icc.2 (by norm_num)))
  have : PathConnectedSpace (TopPair.ofSubset (X := TopCat.of (Set.Icc (-1 : ℝ) 1))
      {x | x.1 = -1 ∨ x.1 = 1}).fst := ‹_›
  exact chainSequence_δ_ne_zero_of_not_joined R _ _ _ not_joined_endpoints

/-- Exactness of the sequence of the pair at `H_{n+1}(X, A)`, in terms of elements. -/
theorem chainSequence_δ_eq_zero_iff (n : ℕ) (x : P.singularHomology R (n + 1)) :
    ((chainSequence_shortExact R P).δ (n + 1) n rfl).hom x = 0 ↔
      ∃ y : ((TopCat.singularChainComplex R).obj P.fst).homology (n + 1),
        (HomologicalComplex.homologyMap
          (cokernel.π ((TopCat.singularChainComplex R).map P.map)) (n + 1)).hom y = x := by
  have hS := chainSequence_shortExact R P
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ (n + 1) n rfl) x
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f => f.hom y) (hS.comp_δ (n + 1) n rfl)

/-- Exactness of the sequence of the pair at `H_n(A)`, in terms of elements. -/
theorem chainSequence_homologyMap_eq_zero_iff (n : ℕ)
    (y : ((TopCat.singularChainComplex R).obj P.snd).homology n) :
    (HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map P.map) n).hom y = 0 ↔
      ∃ x : P.singularHomology R (n + 1),
        ((chainSequence_shortExact R P).δ (n + 1) n rfl).hom x = y := by
  have hS := chainSequence_shortExact R P
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ (n + 1) n rfl) y
  · rintro ⟨x, rfl⟩
    exact congrArg (fun f => f.hom x) (hS.δ_comp (n + 1) n rfl)

/-- If the subspace is a retract of the total space, the connecting map vanishes. -/
theorem chainSequence_δ_eq_zero_of_retraction (r : P.fst ⟶ P.snd) (hr : P.map ≫ r = 𝟙 P.snd)
    (n : ℕ) : (chainSequence_shortExact R P).δ (n + 1) n rfl = 0 := by
  have hS := chainSequence_shortExact R P
  have h1 : HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map P.map) n ≫
      HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map r) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, hr,
      (TopCat.singularChainComplex R).map_id, HomologicalComplex.homologyMap_id]
  calc (chainSequence_shortExact R P).δ (n + 1) n rfl
      = (chainSequence_shortExact R P).δ (n + 1) n rfl ≫
          HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map P.map) n ≫
          HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map r) n := by
        rw [h1, Category.comp_id]
    _ = 0 := by rw [← Category.assoc, hS.δ_comp (n + 1) n rfl, zero_comp]

/-- The map of sequences of chain complexes induced by a map of pairs. -/
def chainSequenceMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    chainSequence R P ⟶ chainSequence R Q where
  τ₁ := (TopCat.singularChainComplex R).map (TopPair.Hom.snd f)
  τ₂ := (TopCat.singularChainComplex R).map (TopPair.Hom.fst f)
  τ₃ := cokernel.map _ _ ((TopCat.singularChainComplex R).map (TopPair.Hom.snd f))
    ((TopCat.singularChainComplex R).map (TopPair.Hom.fst f))
    (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])
  comm₁₂ := by
    change _ ≫ (TopCat.singularChainComplex R).map Q.map =
      (TopCat.singularChainComplex R).map P.map ≫ _
    rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]
  comm₂₃ := by
    change _ ≫ cokernel.π _ = cokernel.π _ ≫ cokernel.map _ _ _ _ _
    rw [cokernel.π_desc]

/-- Naturality of the connecting map in the pair. -/
theorem chainSequence_δ_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    (chainSequence_shortExact R P).δ (n + 1) n rfl ≫
        HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map (TopPair.Hom.snd f)) n =
      HomologicalComplex.homologyMap
        (cokernel.map _ _ ((TopCat.singularChainComplex R).map (TopPair.Hom.snd f))
          ((TopCat.singularChainComplex R).map (TopPair.Hom.fst f))
          (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])) (n + 1) ≫
        (chainSequence_shortExact R Q).δ (n + 1) n rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (chainSequenceMap R f)
    (chainSequence_shortExact R P) (chainSequence_shortExact R Q) (n + 1) n rfl

/-- Over `ℚ`, if the negative of the connecting map also satisfied the formula `∂[α] = [∂α]`,
the connecting map would vanish. -/
theorem chainSequence_δ_eq_zero_of_neg_formula (P : TopPair.{0}) (n : ℕ)
    (H : ∀ (α : ((TopCat.singularChainComplex ℚ).obj P.fst).X (n + 1))
      (β : ((TopCat.singularChainComplex ℚ).obj P.snd).X n),
      (((TopCat.singularChainComplex ℚ).map P.map).f n).hom β =
        (((TopCat.singularChainComplex ℚ).obj P.fst).d (n + 1) n).hom α →
      ∃ (a : (P.singularChainComplex ℚ).cycles (n + 1))
        (b : ((TopCat.singularChainComplex ℚ).obj P.snd).cycles n),
        ((P.singularChainComplex ℚ).iCycles (n + 1)).hom a =
          ((cokernel.π ((TopCat.singularChainComplex ℚ).map P.map)).f (n + 1)).hom α ∧
        (((TopCat.singularChainComplex ℚ).obj P.snd).iCycles n).hom b = β ∧
        (-(chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
            (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) =
          (((TopCat.singularChainComplex ℚ).obj P.snd).homologyπ n).hom b) :
    (chainSequence_shortExact ℚ P).δ (n + 1) n rfl = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  obtain ⟨α, β, a, h, hα, rfl⟩ := exists_chain_of_relativeClass ℚ P n c
  obtain ⟨a', b', ha', hb', e'⟩ := H α β h
  obtain ⟨a'', b'', ha'', hb'', e''⟩ := chainSequence_δ_class ℚ P n α β h
  have hinjX := (ModuleCat.mono_iff_injective ((P.singularChainComplex ℚ).iCycles (n + 1))).1
    inferInstance
  have hinjA := (ModuleCat.mono_iff_injective
    (((TopCat.singularChainComplex ℚ).obj P.snd).iCycles n)).1 inferInstance
  have ea' : a' = a := hinjX (ha'.trans hα.symm)
  have ea'' : a'' = a := hinjX (ha''.trans hα.symm)
  have eb : b' = b'' := hinjA (hb'.trans hb''.symm)
  rw [ea', eb] at e'
  rw [ea''] at e''
  have hx : -(((chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
      (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a)) =
      ((chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
        (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) := e'.trans e''.symm
  have h2 : (2 : ℚ) • ((chainSequence_shortExact ℚ P).δ (n + 1) n rfl).hom
      (((P.singularChainComplex ℚ).homologyπ (n + 1)).hom a) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hx]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end TopPair
