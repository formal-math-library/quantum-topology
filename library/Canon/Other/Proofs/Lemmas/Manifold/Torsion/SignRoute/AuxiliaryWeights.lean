import Canon.Other.Proofs.Lemmas.Manifold.Link.SublinkCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorValues
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSubdivisionLink
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffClasses
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffCoresSign

/-!
# Linking values of a link with more components

When the exterior of a link lies in that of a sublink as the complement of a larger subcomplex,
some linking values of the link agree at the components of the sublink with given ones of the
sublink. On the cells off the subcomplex they give weights with one sign and one monomial times
the Alexander–Conway function as torsion.

## Main results

* `Canon.SmoothTriangulation.exists_linkingValues_sublink`
* `Canon.SmoothTriangulation.sum_vertices_simplexIncidence`,
  `Canon.SmoothTriangulation.sum_simplexIncidence_mul_eq_zero`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_sign_torsion_cells`
-/

noncomputable section

open Set Function Topology Complex
open scoped Manifold
open Canon.BasedChainComplex (IsSquareZero twist ofFaces weightTwist)

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {T T' : SmoothTriangulation 3 M} {C C' : Finset (Fin T.numVertices)}

/-- Linking values of a sublink extend to linking values of the link off a larger subcomplex,
without potential at the other components. -/
theorem exists_linkingValues_sublink {L L' : Link}
    {ι : Fin L.numComponents → Fin L'.numComponents} (hinj : Injective ι)
    (hι : ∀ i, L'.curve (ι i) = L.curve i) (hCC : C ⊆ C')
    (E : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (e' : ↥(L'.sphereImage)ᶜ ≃ₜ ↥(T.simplex C')ᶜ)
    (hEe : ∀ q, (E (Link.sublinkInclusion ι hι q) : M) = e' q)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i,
        W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map E.symm.continuous)) +
          θ y i - θ x i) :
    ∃ (W' : ↥(T.simplex C')ᶜ → ↥(T.simplex C')ᶜ → Fin L'.numComponents → ℤ)
      (θ' : ↥(T.simplex C')ᶜ → Fin L'.numComponents → ℤ),
      (∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C')ᶜ) (γ : Path x y),
        (∀ t, (γ t : M) ∈ T.simplex s) → ∀ j,
          W' x y j = -L'.linkingCocycle j (Hurewicz.pathSimplex (γ.map e'.symm.continuous)) +
            θ' y j - θ' x j) ∧
      (∀ j, j ∉ range ι → ∀ x, θ' x j = 0) ∧
      ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C')ᶜ) (z w : ↥(T.simplex C)ᶜ),
        (x : M) ∈ T.simplex s → (y : M) ∈ T.simplex s → (z : M) = x → (w : M) = y →
          ∀ i, W' x y (ι i) = W z w i := by
  choose ξ hξ using fun i => Link.exists_potential_linkingCocycle_sublink ι hι i
  have hsub : (T.simplex C')ᶜ ⊆ (T.simplex C)ᶜ := compl_subset_compl.2 fun x hx =>
    (Triangulation.mem_simplex_iff_weights _).2
      (closedSimplex_mono hCC ((Triangulation.mem_simplex_iff_weights _).1 hx))
  let inc : C(↥(T.simplex C')ᶜ, ↥(T.simplex C)ᶜ) :=
    ⟨inclusion hsub, continuous_inclusion hsub⟩
  have hinc : ∀ x, E.symm (inc x) = Link.sublinkInclusion ι hι (e'.symm x) := fun x => by
    rw [E.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hEe, e'.apply_symm_apply]
    rfl
  let θ' : ↥(T.simplex C')ᶜ → Fin L'.numComponents → ℤ := fun x =>
    extend ι (fun i => θ (inc x) i + ξ i (e'.symm x)) 0
  obtain ⟨W', hW'⟩ := T.exists_linkingValues_off e' θ'
  refine ⟨W', θ', hW', fun j hj x => extend_apply' _ _ _ hj, ?_⟩
  intro s hs x y z w hx hy hz hw i
  obtain rfl : z = inc x := Subtype.ext hz
  obtain rfl : w = inc y := Subtype.ext hw
  obtain ⟨γ, hγ⟩ := IsFlagSubdivision.exists_path_off hs hx hy
  rw [hW' s hs x y γ hγ, hW s hs _ _ (γ.map inc.continuous) hγ]
  have e1 : L.linkingCocycle i (Hurewicz.pathSimplex ((γ.map inc.continuous).map
      E.symm.continuous)) = L.linkingCocycle i (Hurewicz.pathSimplex
        ((γ.map e'.symm.continuous).map (Link.sublinkInclusion ι hι).continuous)) :=
    congrArg (fun p => L.linkingCocycle i p) (ContinuousMap.ext fun l => hinc _)
  rw [e1, hξ i (γ.map e'.symm.continuous)]
  simp only [θ', hinj.extend_apply]
  ring

variable [T2Space M] [CompactSpace M] [CWComplex (univ : Set M)]
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- The incidences of the vertices in an edge add up to zero. -/
theorem sum_vertices_simplexIncidence [Fintype (Σ n, Cell M n)]
    (o : ManifoldOrientation (𝓡 3) M)
    {cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces}}
    (hcell : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1)
    (t : Σ n, Cell M n) :
    ∑ x with x.1 = 0, simplexIncidence (cell x).1 (cell t).1 = 0 := by
  classical
  obtain ⟨-, -, h⟩ := exists_faces_isExactAbove (T := T) o
  have h1 := (cell.sum_comp fun r : {s // s ∈ T.complex.faces} =>
    simplexIncidence r.1 (cell t).1 * if r.1.card - 1 = 0 then 1 else 0).trans (h (cell t))
  refine Eq.trans ?_ h1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(hcell x).1]
  simp

omit [CompactSpace M] in
/-- The tetrahedra of a cycle of simplices have no boundary. -/
theorem sum_simplexIncidence_mul_eq_zero [Fintype (Σ n, Cell M n)] [Fintype (Cell M 3)]
    [DecidableEq (Cell M 2)] {cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces}}
    (hcell : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1)
    {nz : Cell M 3 → ℤ}
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if (T.toTriangulation.isSimplicialCells cell hcell).facet t k
      = G then (-1) ^ (k : ℕ) * nz t else 0) = 0)
    {μ : (Σ n, Cell M n) → ℝ} (hμn : ∀ t, μ ⟨3, t⟩ = nz t) (hμ : ∀ a, μ a ≠ 0 → a.1 = 3)
    (r : Σ n, Cell M n) :
    ∑ t, (simplexIncidence (cell r).1 (cell t).1 : ℝ) * μ t = 0 := by
  classical
  have hs := T.toTriangulation.isSimplicialCells cell hcell
  refine (Fintype.sum_of_injective (fun t : Cell M 3 => (⟨3, t⟩ : Σ n, Cell M n))
    sigma_mk_injective (fun t => (simplexIncidence (cell r).1 (cell ⟨3, t⟩).1 : ℝ) * nz t) _
    (fun a ha => ?_) fun t => ?_).symm.trans ?_
  · by_contra h0
    obtain ⟨k, t⟩ := a
    obtain rfl : k = 3 := hμ _ (right_ne_zero_of_mul h0)
    exact ha ⟨t, rfl⟩
  · rw [hμn]
  by_cases hr : r.1 = 2
  · obtain ⟨k, G⟩ := r
    obtain rfl : k = 2 := hr
    have h : ((∑ t, ∑ k : Fin 4, if hs.facet t k = G then (-1) ^ (k : ℕ) * nz t else 0 : ℤ) : ℝ) =
        0 := by rw [hcyc G, Int.cast_zero]
    refine Eq.trans ?_ h
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hs.simplexIncidence_face_two G t]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [show simplexIncidence (cell r).1 (cell ⟨3, t⟩).1 = 0 from by_contra fun h0 => hr ?_]
    · simp
    obtain ⟨v, hv, hvr⟩ := exists_erase_of_simplexIncidence_ne_zero h0
    have := congrArg Finset.card hvr
    rw [Finset.card_erase_of_mem hv, (hcell _).1, (hcell r).1] at this
    simp at this
    omega

open Classical in
/-- Twisted by linking values between marks of their simplices, the cells off the subcomplex of
a link have at generic parameters, with one sign, a monomial times the Alexander–Conway function
as torsion. -/
theorem IsFlagSubdivision.exists_sign_torsion_cells (hFl : T.IsFlagSubdivision T' F)
    (o : ManifoldOrientation (𝓡 3) M)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    [Fintype (Σ n, Cell M n)] {L : Link} {m : ℕ} (hm : L.numComponents = m)
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i,
        W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ y i - θ x i)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ f : {s // s ∈ T.complex.faces}, ¬f.1 ⊆ C → (pt f : M) ∈ T.simplex f.1)
    {g : Fin m → (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ}
    (hg : ∀ i r t, ¬(cell r).1 ⊆ C → simplexIncidence (cell r).1 (cell t).1 ≠ 0 →
      g i r t = ((-W (pt (cell t)) (pt (cell r))) (i.cast hm.symm) : ℤ))
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    (∀ i r t t' s, ¬(cell r).1 ⊆ C → simplexIncidence (cell r).1 (cell t).1 ≠ 0 →
      simplexIncidence (cell t).1 (cell s).1 ≠ 0 → simplexIncidence (cell r).1 (cell t').1 ≠ 0 →
      simplexIncidence (cell t').1 (cell s).1 ≠ 0 →
        g i r t + g i t s = g i r t' + g i t' s) ∧
    ∃ (ε : ℤˣ) (v : Fin m → ℤ), ∀ u : Fin m → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ (hQ : IsSquareZero (fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1)
        fun r t => weightTwist (fun r t : Σ n, Cell M n => simplexIncidence (cell r).1 (cell t).1)
          g u r t)
        (hA : (ofFaces _ _ hQ).IsAcyclic),
        hA.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f (u ∘ Fin.cast hm) := by
  subst hm
  have hsub : ∀ {r t : {s // s ∈ T.complex.faces}}, simplexIncidence r.1 t.1 ≠ 0 → r.1 ⊆ t.1 :=
    fun h0 => by
      obtain ⟨v, -, e'⟩ := exists_erase_of_simplexIncidence_ne_zero h0
      exact e' ▸ Finset.erase_subset _ _
  refine ⟨fun i r t t' s hr h₁ h₂ h₁' h₂' => ?_, ?_⟩
  · have ht := fun h => hr ((hsub h₁).trans h)
    have ht' := fun h => hr ((hsub h₁').trans h)
    have key : ∀ {x : Σ n, Cell M n}, simplexIncidence (cell r).1 (cell x).1 ≠ 0 →
        simplexIncidence (cell x).1 (cell s).1 ≠ 0 →
        W (pt (cell s)) (pt (cell x)) + W (pt (cell x)) (pt (cell r)) =
          W (pt (cell s)) (pt (cell r)) := fun a b =>
      linkingValues_add_marks hW hpt hr (hsub a) (hsub b)
    rw [hg i r t hr h₁, hg i t s ht h₂, hg i r t' hr h₁', hg i t' s ht' h₂', ← Int.cast_add,
      ← Int.cast_add]
    have e1 := congrFun ((key h₁ h₂).trans (key h₁' h₂').symm) i
    simp only [Pi.add_apply, Pi.neg_apply, Fin.cast_eq_self] at e1 ⊢
    exact congrArg _ (by linarith)
  obtain ⟨⟨o', hE⟩, -⟩ := exists_faces_isExactAbove (T := T) o
  obtain ⟨τ, hτ, -⟩ := L.exists_isOpenTubeFamily_notMem isClosed_empty (disjoint_empty _)
  obtain ⟨ε, k, hk⟩ := hFl.exists_sign_torsion_off_eq_monomial C hE hτ e W θ hW pt hpt hf
  have hdeg : ∀ a : Σ n, Cell M n, (cell a).1.card - 1 = a.1 := fun a => by
    rw [(hcell a).1, Nat.add_sub_cancel]
  let φ : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} ≃
      {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} := cell.subtypeEquiv fun _ => Iff.rfl
  obtain ⟨ε', hε'⟩ := BasedChainComplex.exists_sign_forall_torsion_ofFaces_equiv (F := ℂ)
    (deg := fun t : {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
    (deg' := fun a : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C} => a.1.1) φ.symm fun t => by
      obtain ⟨a, rfl⟩ := φ.surjective t
      rw [φ.symm_apply_apply]
      exact (hdeg a.1).symm
  refine ⟨ε' * ε, k, fun u hu hQ hA => ?_⟩
  have hval : ∀ r t : {a : Σ n, Cell M n // ¬(cell a).1 ⊆ C},
      (twist (fun r t : {s // s ∈ T.complex.faces} => simplexIncidence r.1 t.1)
        (fun r t => exponentChar u (-W (pt t) (pt r))) (cell r.1) (cell t.1) : ℂ) =
      weightTwist (fun r t : Σ n, Cell M n => simplexIncidence (cell r).1 (cell t).1) g u r.1
        t.1 := fun r t => by
    simp only [twist, weightTwist, coe_exponentChar]
    by_cases h0 : simplexIncidence (cell r.1).1 (cell t.1).1 = 0
    · simp [h0]
    refine congrArg (fun x => _ * exp (2 * x)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hg i _ _ r.2 h0, ofReal_intCast, mul_comm, Fin.cast_eq_self]
  have hQ' : IsSquareZero (fun t : {t : {s // s ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
      fun r t => (twist (fun r t : {s // s ∈ T.complex.faces} => simplexIncidence r.1 t.1)
        (fun r t => exponentChar u (-W (pt t) (pt r))) r.1 t.1 : ℂ) := fun r t h => by
    obtain ⟨r, rfl⟩ := φ.surjective r
    obtain ⟨t, rfl⟩ := φ.surjective t
    simp only [φ, Equiv.subtypeEquiv_apply, hdeg] at h ⊢
    refine Eq.trans (Finset.sum_equiv φ (fun q => ?_) fun q _ => ?_).symm (hQ r t h)
    · simp only [φ, Equiv.subtypeEquiv_apply, Finset.mem_filter, Finset.mem_univ, true_and, hdeg]
    · simp only [φ, Equiv.subtypeEquiv_apply]
      rw [hval r q, hval q t]
  obtain ⟨hiff, heq⟩ := hε' _ _ hQ' hQ fun r t => by
    obtain ⟨r, rfl⟩ := φ.surjective r
    obtain ⟨t, rfl⟩ := φ.surjective t
    rw [φ.symm_apply_apply, φ.symm_apply_apply]
    exact (hval r t).symm
  rw [heq (hiff.2 hA) hA, (hk u hu hQ').2 (hiff.2 hA)]
  simp only [Fin.cast_refl, Function.comp_id]
  push_cast
  ring

end Canon.SmoothTriangulation

end
