import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChangeOfBases
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualEdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialFundamentalCycle

/-!
# Classes carried to the faces off a subcomplex

An isomorphism that permutes and signs the cells carries a complex to that of the faces off a
subcomplex, and a chain to the restriction of a function on the faces. Weights that are minus
numbers on the halves of the dual edges, changed by a potential, make of a fundamental cycle the
surface of these numbers up to a boundary. So a basis of the homology by arcs, surfaces and the
fundamental cycle is carried to one by arcs, weighted cycles and the fundamental cycle.

## Main results

* `Canon.BasedChainComplex.monomialEquiv_eq_offChain`
* `Canon.BasedChainComplex.weightedChain_eq_faceCoefficient_sub`
* `Canon.BasedChainComplex.exists_offClasses`
* `Canon.IsSimplicialCells.weightedChain_eq_faceCoefficient_sub`
-/

noncomputable section

open Finset Module Topology

namespace Canon

namespace BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ}

/-- Weights that differ by a potential make of a cycle chains that differ by a boundary. -/
theorem weightedChain_eq_sub_boundary {g a : σ → σ → ℝ} {φ μ : σ → ℝ} {r : σ}
    (hg : ∀ t, d r t ≠ 0 → μ t ≠ 0 → g r t = a r t + (φ r - φ t))
    (hμ : ∑ t, (d r t : ℝ) * μ t = 0) :
    weightedChain d g μ r = weightedChain d a μ r - weightedChain d 1 (fun t => φ t * μ t) r := by
  have h : ∀ t, weighted d g r t * μ t =
      weighted d a r t * μ t + φ r * ((d r t : ℝ) * μ t) - (d r t : ℝ) * (φ t * μ t) := fun t => by
    by_cases h₁ : d r t = 0
    · simp [weighted, h₁]
    by_cases h₂ : μ t = 0
    · simp [h₂]
    simp only [weighted, hg t h₁ h₂]
    ring
  simp only [weightedChain, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hμ, mul_zero, add_zero]
  simp [weighted]

/-- Minus the numbers on the halves of the dual edges, changed by a potential, make of a cycle of
tetrahedra the surface of these numbers up to a boundary. -/
theorem weightedChain_eq_faceCoefficient_sub {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {e₂ : κ → σ} {e₃ : ι → σ} (he₃ : Function.Injective e₃) {facet : ι → Fin 4 → κ}
    (hd : ∀ F t, d (e₂ F) (e₃ t) = ∑ k : Fin 4, if facet t k = F then (-1) ^ (k : ℕ) else 0)
    {n : ι → ℤ} {μ : σ → ℝ} (hμn : ∀ t, μ (e₃ t) = n t)
    (hsupp : ∀ s, μ s ≠ 0 → s ∈ Set.range e₃)
    (a : ι → Fin 4 → ℤ) {g : σ → σ → ℝ} {φ : σ → ℝ} (F : κ)
    (hμ : ∑ s, (d (e₂ F) s : ℝ) * μ s = 0)
    (hg : ∀ t k, facet t k = F →
      g (e₂ F) (e₃ t) = -(a t k : ℝ) + (φ (e₂ F) - φ (e₃ t))) :
    weightedChain d g μ (e₂ F) = (faceCoefficient n facet a F : ℝ) -
      weightedChain d 1 (fun s => φ s * μ s) (e₂ F) := by
  classical
  rw [weightedChain_eq_sub_boundary (a := fun r s => g r s - (φ r - φ s))
    (fun t _ _ => (sub_add_cancel _ _).symm) hμ, sub_left_inj, weightedChain,
    ← sum_subset (s₁ := univ.map ⟨e₃, he₃⟩) (subset_univ _) fun s _ hs => ?_, sum_map]
  swap
  · refine mul_eq_zero_of_right _ (by_contra fun h => hs ?_)
    obtain ⟨t, rfl⟩ := hsupp s h
    exact mem_map_of_mem _ (mem_univ t)
  simp only [faceCoefficient, Int.cast_neg, Int.cast_sum, ← sum_neg_distrib, Int.cast_ite,
    Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_zero]
  refine sum_congr rfl fun t _ => ?_
  simp only [Function.Embedding.coeFn_mk, weighted, hd, hμn, Int.cast_sum, Int.cast_ite,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : facet t k = F
  · rw [if_pos hk, if_pos hk, hg t k hk]
    ring
  · simp [if_neg hk]

variable {off : σ → Prop} [DecidablePred off]
  (h : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ))

/-- A chain whose coordinates are the signs times the values of a function on the faces is carried
to the restriction of the function. -/
theorem monomialEquiv_eq_offChain {C : BasedChainComplex ℝ}
    (π : ∀ i, Fin (C.rank i) ≃ Fin ((offComplex h).rank i)) (η : ∀ i, Fin (C.rank i) → ℤˣ)
    {i : ℕ} {x : C.Chains i} {S : σ → ℝ}
    (hx : ∀ k, x k = ((η i k : ℤ) : ℝ) *
      S (faceEquiv (fun s : Subtype off => deg s) i (π i k)).1.1) :
    monomialEquiv π η i x = offChain h i S := by
  funext l
  rw [monomialEquiv_apply, hx, Equiv.apply_symm_apply, ← mul_assoc, ← Int.cast_mul,
    Int.units_coe_mul_self, Int.cast_one, one_mul]
  rfl

variable {C : BasedChainComplex ℝ} {π : ∀ i, Fin (C.rank i) ≃ Fin ((offComplex h).rank i)}
  {η : ∀ i, Fin (C.rank i) → ℤˣ}
  (he : ∀ i x, (offComplex h).d i (monomialEquiv π η (i + 1) x) = monomialEquiv π η i (C.d i x))

/-- A basis of the homology by arcs, surfaces and a top cycle is carried to one by the restrictions
of their functions on the faces, the surfaces changed by boundaries. -/
theorem exists_offClasses (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s) (hbQ : C.HomologyBasis) {n : ℕ}
    (bQ₀ : C.betti 0 = 0) (bQ₁ : C.betti 1 = n) (bQ₂ : C.betti 2 = n + 1) (bQ₃ : C.betti 3 = 1)
    (arcC : Fin n → C.cycles 1) (harcC : ∀ j, C.homologyMk 1 (arcC (j.cast bQ₁)) = hbQ 1 j)
    (arc : Fin n → σ → ℝ) (arc_eq : ∀ a k, (arcC a : C.Chains 1) k = ((η 1 k : ℤ) : ℝ) *
      arc a (faceEquiv (fun s : Subtype off => deg s) 1 (π 1 k)).1.1)
    (surface : Fin (n + 1) → C.cycles 2)
    (hsurface : ∀ j, C.homologyMk 2 (surface (j.cast bQ₂)) = hbQ 2 j)
    (S : Fin (n + 1) → σ → ℝ) (surface_eq : ∀ b k, (surface b : C.Chains 2) k =
      ((η 2 k : ℤ) : ℝ) * S b (faceEquiv (fun s : Subtype off => deg s) 2 (π 2 k)).1.1)
    (top : C.cycles 3) (htop : ∀ j, C.homologyMk 3 top = hbQ 3 j) (μ : σ → ℝ)
    (top_eq : ∀ k, (top : C.Chains 3) k = ((η 3 k : ℤ) : ℝ) *
      μ (faceEquiv (fun s : Subtype off => deg s) 3 (π 3 k)).1.1)
    (w T : Fin (n + 1) → σ → ℝ)
    (hw : ∀ b r, off r → deg r = 2 → w b r = S b r - weightedChain d 1 (T b) r) :
    (∀ a r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0) ∧
      ∃ (_ : (offComplex h).betti 0 = 0) (b₁ : (offComplex h).betti 1 = n)
        (b₂ : (offComplex h).betti 2 = n + 1) (_ : (offComplex h).betti 3 = 1)
        (z : ∀ i, Fin ((offComplex h).betti i) → (offComplex h).cycles i),
        (∀ i j, (offComplex h).homologyMk i (z i j) = mapHomologyBasis _ he hbQ i j) ∧
        (∀ j, (z 1 j).1 = offChain h 1 (arc (j.cast b₁))) ∧
        (∀ j, (z 2 j).1 = offChain h 2 (w (j.cast b₂))) ∧
        ∀ j, (z 3 j).1 = offChain h 3 μ := by
  classical
  have hval : ∀ {i} (x : C.cycles i) {y : σ → ℝ}, (∀ k, (x : C.Chains i) k = ((η i k : ℤ) : ℝ) *
      y (faceEquiv (fun s : Subtype off => deg s) i (π i k)).1.1) →
      (cyclesEquiv (monomialEquiv π η) he i x).1 = offChain h i y := fun x y hx =>
    monomialEquiv_eq_offChain h π η hx
  have hdiff : ∀ b, offChain h 2 (w b) - offChain h 2 (S b) ∈ (offComplex h).boundaries 2 := by
    intro b
    refine ⟨-offChain h 3 (T b), ?_⟩
    rw [map_neg, d_offChain h hdeg hup, ← map_sub, ← map_neg]
    exact offChain_eq_of_forall h fun r hr hi => by
      rw [Pi.sub_apply, Pi.neg_apply, hw b r hr hi]
      ring
  have hwc : ∀ b, offChain h 2 (w b) ∈ (offComplex h).cycles 2 := fun b => by
    have := add_mem ((offComplex h).boundaries_le_cycles 2 (hdiff b))
      (hval (surface b) (surface_eq b) ▸ (cyclesEquiv (monomialEquiv π η) he 2 (surface b)).2)
    rwa [sub_add_cancel] at this
  have harc : ∀ a r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0 := fun a r hr hi => by
    refine eq_of_offChain_eq h (z' := 0) ?_ hr hi
    rw [map_zero, ← d_offChain h hdeg hup]
    exact (congrArg ((offComplex h).d 0) (hval (arcC a) (arc_eq a)).symm).trans
      (cyclesEquiv (monomialEquiv π η) he 1 (arcC a)).2
  have b : ∀ i, (offComplex h).betti i = C.betti i := betti_eq_of_equiv _ he
  let z : ∀ i, Fin ((offComplex h).betti i) → (offComplex h).cycles i := fun i => match i with
    | 1 => fun j => cyclesEquiv _ he 1 (arcC (j.cast ((b 1).trans bQ₁)))
    | 2 => fun j => ⟨_, hwc (j.cast ((b 2).trans bQ₂))⟩
    | 3 => fun _ => cyclesEquiv _ he 3 top
    | i => fun j => (Submodule.Quotient.mk_surjective _ (mapHomologyBasis _ he hbQ i j)).choose
  refine ⟨harc, (b 0).trans bQ₀, (b 1).trans bQ₁, (b 2).trans bQ₂, (b 3).trans bQ₃, z, ?_,
    fun j => hval _ (arc_eq _), fun j => rfl, fun j => hval _ top_eq⟩
  have hmap : ∀ i (x : C.cycles i) (j : Fin ((offComplex h).betti i)),
      C.homologyMk i x = hbQ i (j.cast (b i)) →
      (offComplex h).homologyMk i (cyclesEquiv _ he i x) = mapHomologyBasis _ he hbQ i j :=
    fun i x j hx => by
      rw [← homologyEquiv_homologyMk, hx]
      simp [mapHomologyBasis]
  rintro (_ | _ | _ | _ | i) j
  · exact (Submodule.Quotient.mk_surjective _ _).choose_spec
  · exact hmap 1 _ j (harcC (j.cast (b 1)))
  · refine Eq.trans ?_ (hmap 2 (surface (j.cast ((b 2).trans bQ₂))) j (hsurface (j.cast (b 2))))
    refine (Submodule.Quotient.eq _).2 ?_
    show _ - _ ∈ (offComplex h).boundaries 2
    rw [hval _ (surface_eq _)]
    exact hdiff _
  · exact hmap 3 _ j (htop _)
  · exact (Submodule.Quotient.mk_surjective _ _).choose_spec

end BasedChainComplex

namespace IsSimplicialCells

open BasedChainComplex (weightedChain)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {V : Type} [Fintype V] [LinearOrder V] {q : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  (hs : IsSimplicialCells q face)

/-- The incidence of a triangle in a tetrahedron is the signed sum over the facets equal to it. -/
theorem simplexIncidence_face_two [DecidableEq (Cell X 2)] (F : Cell X 2) (t : Cell X 3) :
    simplexIncidence (face 2 F) (face 3 t) =
      ∑ k : Fin 4, if hs.facet t k = F then (-1) ^ (k : ℕ) else 0 := by
  rw [simplexIncidence_eq_sum (hs.card_face 3 t)]
  refine sum_congr rfl fun k _ => ?_
  rw [← hs.face_facet]
  exact if_congr ⟨fun e => eq_of_heq (Sigma.mk.inj_iff.1 (hs.face_injective
    (a₁ := ⟨2, hs.facet t k⟩) (a₂ := ⟨2, F⟩) e)).2, fun e => e ▸ rfl⟩ rfl rfl

variable [Fintype (Σ n, Cell X n)] [Fintype (Cell X 3)] [DecidableEq (Cell X 2)]

/-- At a triangle the weighted boundary of a cycle of tetrahedra, the weights minus numbers on
the halves of the dual edges changed by a potential, is the surface of these numbers up to a
boundary. -/
theorem weightedChain_eq_faceCoefficient_sub {n : Cell X 3 → ℤ} {μ : (Σ n, Cell X n) → ℝ}
    (hμn : ∀ t, μ ⟨3, t⟩ = n t) (hsupp : ∀ s, μ s ≠ 0 → s.1 = 3)
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (a : Cell X 3 → Fin 4 → ℤ) {g : (Σ n, Cell X n) → (Σ n, Cell X n) → ℝ}
    {φ : (Σ n, Cell X n) → ℝ} (F : Cell X 2) (hg : ∀ t k, hs.facet t k = F →
      g ⟨2, F⟩ ⟨3, t⟩ = -(a t k : ℝ) + (φ ⟨2, F⟩ - φ ⟨3, t⟩)) :
    weightedChain (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2)) g μ ⟨2, F⟩ =
      (faceCoefficient n hs.facet a F : ℝ) -
        weightedChain (fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2)) 1
          (fun s => φ s * μ s) ⟨2, F⟩ := by
  classical
  have he : Function.Injective fun t : Cell X 3 => (⟨3, t⟩ : Σ n, Cell X n) :=
    sigma_mk_injective
  have hrange : ∀ s, μ s ≠ 0 → s ∈ Set.range fun t : Cell X 3 => (⟨3, t⟩ : Σ n, Cell X n) := by
    rintro ⟨k, t⟩ h
    obtain rfl : k = 3 := hsupp _ h
    exact ⟨t, rfl⟩
  refine BasedChainComplex.weightedChain_eq_faceCoefficient_sub (σ := Σ n, Cell X n)
    (d := fun r s => simplexIncidence (face r.1 r.2) (face s.1 s.2)) (ι := Cell X 3)
    (κ := Cell X 2) (e₂ := fun F => ⟨2, F⟩) (e₃ := fun t => ⟨3, t⟩) (facet := hs.facet) (n := n)
    (μ := μ) (g := g) (φ := φ) he (fun F t => ?hd) hμn hrange a F ?_ hg
  case hd => exact hs.simplexIncidence_face_two F t
  rw [← sum_subset (s₁ := univ.map ⟨_, he⟩) (subset_univ _) fun s _ hs' => ?_, sum_map]
  · have h : ((∑ t, ∑ k : Fin 4, if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0 : ℤ) : ℝ) =
        0 := by rw [hcyc F, Int.cast_zero]
    refine Eq.trans ?_ h
    push_cast
    refine sum_congr rfl fun t _ => ?_
    simp only [Function.Embedding.coeFn_mk, hs.simplexIncidence_face_two, hμn, Int.cast_sum,
      sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  · refine mul_eq_zero_of_right _ (by_contra fun h => hs' ?_)
    obtain ⟨t, rfl⟩ := hrange s h
    exact mem_map_of_mem _ (mem_univ t)

end IsSimplicialCells

end Canon

end
