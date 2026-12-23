/-
The skein algebra of a triangulated surface is a finitely generated module over a subalgebra
which contains finitely many threaded normal curves.
-/
import Canon.Lemmas.QuantumTrace.Injective
import Canon.Lemmas.QuantumTrace.FaceTraceExists
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.OrderlyGeneration.LeadingPolynomial
import Canon.Lemmas.Skein.OrderlyGeneration.LeadingSpan
import Canon.Lemmas.Skein.OrderlyGeneration.NormalGenerators
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# Finite generation of the skein algebra of a triangulated surface over threaded curves

Let `lam` be a smooth ideal triangulation of a surface `S` without boundary.  The face trace of
`lam`, read on the Kauffman bracket skein algebra of the thickened surface, sends the class of a
curve system in normal position to an element of the Chekhov–Fock algebra whose leading term,
for the total degree, is the monomial of its numbers of points on the edges.  Suppose that
finitely many normal simple closed curves `γ j` are given whose vectors of edge numbers generate,
as a monoid, the vectors of edge numbers of all normal curve systems.  Then the skein algebra is
a finitely generated module over every subalgebra which contains the classes of the `γ j`
threaded by the Chebyshev polynomial `T_N`, for a fixed `N > 0`.

With the image of the Chebyshev–Frobenius homomorphism, or the centre, as the subalgebra, this
is the finiteness theorem of Frohman, Kania-Bartoszynska and Lê and of Abdiel and Frohman for
triangulated surfaces; the finitely many curves come from the Hilbert basis of the monoid of the
corner numbers of normal curves.

## Main results

* `Skein.totalDegree`, `Skein.strictMono_totalDegree`: the total degree on the exponents.
* `Skein.IsFaceTrace.hasLeading_curveClass`: the leading term of the trace of a normal curve
  system.
* `Skein.IsFaceTrace.finite_of_forall_aeval_chebyshev_mem`: the finiteness theorem, for a face
  trace.
* `Skein.finite_of_isNormalSystem_of_forall_aeval_chebyshev_mem`: the finiteness theorem.
* `Skein.finite_range_of_isChebyshevFrobenius_of_isNormalSystem`: over the complex numbers, the
  skein algebra is a finitely generated module over the image of a Chebyshev–Frobenius
  homomorphism.
* `Skein.finite_range_of_isChebyshevFrobenius_of_isSmooth`: the same statement without the
  curves: for every surface without boundary with a smooth ideal triangulation, the complex skein
  algebra is a finitely generated module over the image of every Chebyshev–Frobenius
  homomorphism of positive degree.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface Polynomial

universe u v t

noncomputable section

namespace Skein

/-- The total degree on the lattice of exponents indexed by a finite type: the sum of the
exponents. -/
def totalDegree (E : Type*) [Fintype E] : (E → ℤ) →+ ℤ :=
  ∑ e : E, Pi.evalAddMonoidHom (fun _ : E => ℤ) e

/-- The total degree of a vector of exponents is the sum of the exponents. -/
theorem totalDegree_apply {E : Type*} [Fintype E] (k : E → ℤ) : totalDegree E k = ∑ e, k e := by
  simp [totalDegree]

/-- The total degree is strictly increasing for the order of the exponents coordinate by
coordinate. -/
theorem strictMono_totalDegree (E : Type*) [Fintype E] : StrictMono (totalDegree E) := by
  intro k l hkl
  rw [totalDegree_apply, totalDegree_apply]
  obtain ⟨hle, e, he⟩ := Pi.lt_def.1 hkl
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨e, Finset.mem_univ e, he⟩

variable {R : Type*} [CommRing R] {w : Rˣ} {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E}
  {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The leading term of the trace of a normal curve system.**  Let `T` be a face trace of a
smooth ideal triangulation `lam` of a surface without boundary, `B` a bridge map from the
Kauffman bracket skein algebra of the thickened surface to the skein algebra of stated tangles,
and `C` a curve system in normal position which meets the edge `e` in `k e` points.  Then the
image of the class of `C` in the Chekhov–Fock algebra has the leading term `e k` for the total
degree. -/
theorem IsFaceTrace.hasLeading_curveClass [Fintype E] (hT : IsFaceTrace w o lam T)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (B : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₐ[R] CoarseStatedSkein o R (w⁻¹ ^ 2))
    (hB : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      K.1.1 = (L : Set (S × ℝ)) →
        B (SkeinModule.mk (thickenedOrientation o) R (w⁻¹ ^ 2) L) =
          CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)
    {C : Set S} {k : E → ℤ} (hC : lam.IsNormalCurve C k) :
    QuantumTorus.HasLeading (totalDegree E)
      (T (op (B (curveClass o R (w⁻¹ ^ 2) C))) : ChekhovFock R w lam.side) k := by
  have := lam.t2Space
  obtain ⟨n, γ, hγ, hCγ, -⟩ := id hC
  obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc
    (fun i => hγ.toIsCurveSystem.isSmoothSimpleClosedCurve i)
    hγ.toIsCurveSystem.pairwise_disjoint_range
  rw [← hCγ] at hL
  obtain ⟨K, hK⟩ := L.exists_statedSurfaceTangle
  rw [curveClass_eq_mk_of_coe_eq o R _ hL, hB L K hK]
  obtain ⟨hu, hle⟩ := hT.repr_apply_mk_of_isNormalCurve h hC (hK.trans hL)
  exact QuantumTorus.hasLeading_of_forall_le (strictMono_totalDegree E) hu hle

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] [Fintype F] in
/-- The vector of the numbers of points of a normal simple closed curve on the edges has
positive total degree: the curve meets an edge. -/
theorem totalDegree_ncard_pos [Fintype E] {γ : ℝ → S}
    (hγ : lam.IsNormalSystem fun _ : Fin 1 => γ) :
    0 < totalDegree E fun e => ((range γ ∩ lam.edgeSet e).ncard : ℤ) := by
  rw [totalDegree_apply]
  obtain ⟨t, e, hte⟩ := hγ.exists_mem_edgeSet 0
  have hfin : (range γ ∩ lam.edgeSet e).Finite := by
    refine (IdealTriangulation.finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem
      hγ.isEdgeTransverse).subset ?_
    rintro x ⟨hx, hxe⟩
    exact ⟨mem_iUnion.2 ⟨0, hx⟩, mem_iUnion.2 ⟨e, hxe⟩⟩
  have hpos : 0 < (range γ ∩ lam.edgeSet e).ncard :=
    (Set.ncard_pos hfin).2 ⟨γ t, mem_range_self t, hte⟩
  calc (0 : ℤ) < ((range γ ∩ lam.edgeSet e).ncard : ℤ) := by exact_mod_cast hpos
    _ ≤ ∑ e', ((range γ ∩ lam.edgeSet e').ncard : ℤ) :=
      Finset.single_le_sum (f := fun e' => ((range γ ∩ lam.edgeSet e').ncard : ℤ))
        (fun e' _ => by positivity) (Finset.mem_univ e)

/-- **Finite generation over threaded curves, for a face trace.**  Let `T` be a face trace of a
smooth ideal triangulation `lam` of a surface without boundary, and let `γ j` be finitely many
simple closed curves in normal position whose vectors of numbers of points on the edges
generate, as a monoid, the vectors of all curve systems in normal position.  Then the Kauffman
bracket skein algebra of the surface is a finitely generated module over every subalgebra `Z`
which contains, for every `j`, the class of `γ j` threaded by the Chebyshev polynomial `T_N`,
where `N` is a fixed positive number. -/
theorem IsFaceTrace.finite_of_forall_aeval_chebyshev_mem [Nontrivial R]
    (hT : IsFaceTrace w o lam T) (h : lam.IsSmooth (𝓡∂ 2) o) {m : ℕ} (γ : Fin m → ℝ → S)
    (hγ : ∀ j, lam.IsNormalSystem fun _ : Fin 1 => γ j)
    (hgen : ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k →
      k ∈ AddSubmonoid.closure
        (Set.range fun (j : Fin m) (e : E) => ((range (γ j) ∩ lam.edgeSet e).ncard : ℤ)))
    {N : ℕ} (hN : 0 < N) (Z : Subalgebra R (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)))
    (hZ : ∀ j, aeval (curveClass o R (w⁻¹ ^ 2) (range (γ j))) (Chebyshev.C R N) ∈ Z) :
    Module.Finite Z (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)) := by
  classical
  have := lam.t2Space
  have := lam.finite_edges
  have := Fintype.ofFinite E
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (w⁻¹ ^ 2)
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  -- the trace on the skein algebra of the thickened surface
  let T' : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
      QuantumTorus R w (Surface.edgeForm lam.side) :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hT'apply : ∀ x, T' x = (T (op (B x)) : ChekhovFock R w lam.side) := fun _ => rfl
  have hT'1 : T' 1 = 1 := by
    rw [hT'apply, map_one, op_one, map_one]
    rfl
  have hT'mul : ∀ x y, T' (x * y) = T' y * T' x := fun x y => by
    rw [hT'apply, hT'apply, hT'apply, map_mul, op_mul, map_mul]
    rfl
  -- a normal member of every class
  have hex : ∀ c : Surface.SmoothMulticurveClass S, ∃ (C : Set S) (k : E → ℤ),
      C ∈ c ∧ lam.IsNormalCurve C k := fun c => by
    obtain ⟨C, hCc, k, hk⟩ := Surface.IdealTriangulation.IsNormalCurve.exists_mem h c
    exact ⟨C, k, hCc, hk⟩
  choose C k hCc hk using hex
  have hinj : Function.Injective k := fun c c' hcc' => by
    obtain ⟨h₁, e₁⟩ := hCc c
    obtain ⟨h₂, e₂⟩ := hCc c'
    rw [← e₁, ← e₂]
    exact Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk h h₁ h₂ (hk c) (hcc' ▸ hk c')
  have hlead : ∀ c, QuantumTorus.HasLeading (totalDegree E) (T' (b c)) (k c) := fun c => by
    rw [hb c _ (hCc c)]
    exact hT.hasLeading_curveClass h B hB (hk c)
  -- the generators
  let κ : Fin m → E → ℤ := fun j e => ((range (γ j) ∩ lam.edgeSet e).ncard : ℤ)
  have hκ : ∀ j, lam.IsNormalCurve (range (γ j)) (κ j) := fun j =>
    ⟨1, fun _ => γ j, hγ j, (iUnion_const _).symm, fun _ => rfl⟩
  have hκlead : ∀ j, QuantumTorus.HasLeading (totalDegree E)
      (T' (curveClass o R (w⁻¹ ^ 2) (range (γ j)))) (κ j) := fun j =>
    hT.hasLeading_curveClass h B hB (hκ j)
  have hidx : ∀ j, ∃ c, k c = κ j := fun j =>
    QuantumTorus.exists_eq_of_hasLeading hinj hlead (hκlead j)
  choose idx hidx using hidx
  have hrange : k '' ((Finset.univ.image idx : Finset _) : Set _) = Set.range κ := by
    ext a
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_image, mem_range,
      exists_exists_eq_and, hidx]
  refine QuantumTorus.finite_of_hasLeading hT'1 (fun x y => Or.inr (hT'mul x y)) hinj hlead Z hN
    (Finset.univ.image idx) (fun c hc => ?_) (fun c => ?_) fun c hc => ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    rw [hidx]
    exact totalDegree_ncard_pos (hγ j)
  · rw [hrange]
    exact hgen _ _ (hk c)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨_, hZ j, ?_⟩
    rw [hidx, T'.map_aeval_of_map_mul_rev hT'1 hT'mul]
    have hdeg := (hκlead j).aeval_of_monic (totalDegree_ncard_pos (hγ j))
      (Chebyshev.monic_C_natCast (R := R) hN.ne')
    rwa [Chebyshev.natDegree_C_natCast] at hdeg

/-- **Finite generation of the skein algebra of a triangulated surface over threaded curves.**
Let `lam` be a smooth ideal triangulation of a surface without boundary, and let `γ j` be
finitely many simple closed curves in normal position whose vectors of numbers of points on the
edges generate, as a monoid, the vectors of all curve systems in normal position.  Then the
Kauffman bracket skein algebra of the surface at `A = w⁻²` is a finitely generated module over
every subalgebra `Z` which contains, for every `j`, the class of `γ j` threaded by the Chebyshev
polynomial `T_N`, where `N` is a fixed positive number. -/
theorem finite_of_isNormalSystem_of_forall_aeval_chebyshev_mem [Nontrivial R]
    (o : Manifold.Orientation (𝓡∂ 2) S) (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) (w : Rˣ) {m : ℕ} (γ : Fin m → ℝ → S)
    (hγ : ∀ j, lam.IsNormalSystem fun _ : Fin 1 => γ j)
    (hgen : ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k →
      k ∈ AddSubmonoid.closure
        (Set.range fun (j : Fin m) (e : E) => ((range (γ j) ∩ lam.edgeSet e).ncard : ℤ)))
    {N : ℕ} (hN : 0 < N) (Z : Subalgebra R (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)))
    (hZ : ∀ j, aeval (curveClass o R (w⁻¹ ^ 2) (range (γ j))) (Chebyshev.C R N) ∈ Z) :
    Module.Finite Z (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)) := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_forall_isFaceTrace.{u, v, t} w
  exact (hTr S o F E lam h).finite_of_forall_aeval_chebyshev_mem h γ hγ hgen hN Z hZ

/-- **Finite generation over the image of a Chebyshev–Frobenius homomorphism.**  Let `lam` be a
smooth ideal triangulation of a surface without boundary, and let `γ j` be finitely many simple
closed curves in normal position whose vectors of numbers of points on the edges generate, as a
monoid, the vectors of all curve systems in normal position.  Let `Ch` be a homomorphism of
algebras from the complex skein algebra of the surface at a parameter `ε` to the one at `ξ` which
is a Chebyshev–Frobenius map of positive degree `N`: it threads the Chebyshev polynomial `T_N`
along every framed link.  Then the skein algebra at `ξ` is a finitely generated module over the
image of `Ch`. -/
theorem finite_range_of_isChebyshevFrobenius_of_isNormalSystem
    (o : Manifold.Orientation (𝓡∂ 2) S) (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) {m : ℕ} (γ : Fin m → ℝ → S)
    (hγ : ∀ j, lam.IsNormalSystem fun _ : Fin 1 => γ j)
    (hgen : ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k →
      k ∈ AddSubmonoid.closure
        (Set.range fun (j : Fin m) (e : E) => ((range (γ j) ∩ lam.edgeSet e).ncard : ℤ)))
    {ε ξ : ℂˣ} {N : ℕ} (hN : 0 < N)
    (Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ] SkeinModule (thickenedOrientation o) ℂ ξ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Module.Finite Ch.range (SkeinModule (thickenedOrientation o) ℂ ξ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ξ : ℂ) (n := 2) two_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact ξ.ne_zero (by rw [← hz]; simp)
  obtain rfl : (Units.mk0 z hz0)⁻¹⁻¹ ^ 2 = ξ := by
    rw [inv_inv]
    exact Units.ext hz
  refine finite_of_isNormalSystem_of_forall_aeval_chebyshev_mem o lam h _ γ hγ hgen hN Ch.range
    fun j => ?_
  obtain ⟨c, hinj, hsm, himm, hrange⟩ := exists_circle_of_periodic
    ((hγ j).contMDiff 0) ((hγ j).periodic 0) ((hγ j).mfderiv_ne_zero 0)
    fun t t' htt' => ((hγ j).eq_imp 0 0 t t' htt').2
  rw [← hrange]
  exact ⟨curveClass o ℂ ε (range c), hCh.map_curveClass c hinj hsm himm
    fun _ => BoundarylessManifold.isInteriorPoint⟩

/-- **The skein algebra of a triangulated surface is finite over the image of a
Chebyshev–Frobenius homomorphism.**  Let `S` be an oriented surface without boundary with a
smooth ideal triangulation `lam`, and let `Ch` be a homomorphism of algebras from the complex
skein algebra of `S` at a parameter `ε` to the one at `ξ` which is a Chebyshev–Frobenius map of
positive degree `N`: it threads the Chebyshev polynomial `T_N` along every framed link.  Then the
skein algebra at `ξ` is a finitely generated module over the image of `Ch`.

The edge numbers of the curve systems in normal position are the vectors which come from corner
numbers of the faces (`Surface.IdealTriangulation.IsNormalCurve.exists_cornerNumbers`,
`Surface.IdealTriangulation.exists_isNormalCurve_of_cornerNumbers`), so they form a finitely
generated monoid, generated by the edge numbers of finitely many normal simple closed curves;
the leading terms of the face trace do the rest. -/
theorem finite_range_of_isChebyshevFrobenius_of_isSmooth
    (o : Manifold.Orientation (𝓡∂ 2) S) (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) {ε ξ : ℂˣ} {N : ℕ} (hN : 0 < N)
    (Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ] SkeinModule (thickenedOrientation o) ℂ ξ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Module.Finite Ch.range (SkeinModule (thickenedOrientation o) ℂ ξ) := by
  obtain ⟨m, γ, hγ, hgen⟩ := lam.exists_isNormalSystem_closure_of_cornerNumbers
    (fun C k hC => hC.exists_cornerNumbers h)
    (fun k x hk => Surface.IdealTriangulation.exists_isNormalCurve_of_cornerNumbers h x hk)
  exact finite_range_of_isChebyshevFrobenius_of_isNormalSystem o lam h γ hγ hgen hN Ch hCh

end Skein
