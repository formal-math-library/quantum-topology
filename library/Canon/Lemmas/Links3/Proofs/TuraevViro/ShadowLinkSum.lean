/-
The state sum of a fundamental shadow link in the proofs and the official one.
-/
import Canon.Bridge.Proofs.TuraevViro.ClosedComponents
import Canon.Bridge.Proofs.TuraevViro.InvariantOddStateSum
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Finite
import Canon.Lemmas.Links.Proofs.TuraevViro.OctahedralSum
import Canon.Lemmas.Links3.TuraevViro.SixJSquare
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Assembly
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ShadowSumGrowth
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.TetraSum

/-!
# The state sum of a fundamental shadow link

The proofs on the growth of the Turaev–Viro invariants of fundamental shadow links sum, over the
even colours of the components of a link, the products of the squares of normalised tetrahedral
coefficients. These are the squares of the quantum `6j`-symbols where the six colours are admissible
and zero elsewhere. Times the factors of the vertices and of the second Betti number, their sum is
the Turaev–Viro invariant of the complement of the link.

## Main results

* `Published3.Links.ShadowLinkSum.tetraSquare_eq_ite`
* `Published3.Links.ShadowLinkSum.tetraSquare_turaevViroRoot`
* `Published3.Links.ShadowLinkSum.invariantOdd_eq_shadowSum`
-/

open QuantumGroup TuraevViro TuraevViro.ShadowLink Canon.RobertsDouble FundamentalShadowLink

namespace Published3.Links.ShadowLinkSum

variable {r : ℕ}

/-- The weight of an admissible triple is the reciprocal trihedral coefficient. -/
theorem triangleInv_eq (hr : 2 ≤ r) (A : ℂˣ) {i j k : ℕ} (h : Admissible r i j k) :
    triangleInv r (A ^ 2) i j k = (theta A i j k)⁻¹ := by
  rw [theta_eq_other, triangleInv_rotate, triangleInv_swap, triangleInv, if_pos]
  rw [admissible_iff_other hr] at h
  simp only [Canon.IsAdmissibleTriple, Nat.even_iff] at h ⊢
  omega

/-- The weight of a triple that is not admissible is zero. -/
theorem triangleInv_eq_zero (hr : 2 ≤ r) (q : ℂˣ) {i j k : ℕ} (h : ¬Admissible r i j k) :
    triangleInv r q i j k = 0 :=
  if_neg fun h' => h ((admissible_iff_other hr i j k).2 h')

/-- **The square of the normalised tetrahedral coefficient** of the proofs, by the official
Kauffman–Lins coefficients: that of the tetrahedral coefficient over the trihedral coefficients of
the four faces if the six colours are admissible, and zero otherwise. -/
theorem tetraSquare_eq_ite (hr : 2 ≤ r) (A : ℂˣ) (z : Fin 6 → Colour r) :
    tetraSquare (A ^ 2) z =
      if ∀ i, Admissible r (z (cornerStrands i).1).1 (z (cornerStrands i).2.1).1
        (z (cornerStrands i).2.2).1
      then tet A (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1 ^ 2 /
        (theta A (z 0).1 (z 1).1 (z 2).1 * theta A (z 0).1 (z 4).1 (z 5).1 *
          theta A (z 1).1 (z 3).1 (z 5).1 * theta A (z 2).1 (z 3).1 (z 4).1)
      else 0 := by
  have e₁ : triangleInv r (A ^ 2) (z 5).1 (z 1).1 (z 3).1 =
      triangleInv r (A ^ 2) (z 1).1 (z 3).1 (z 5).1 := triangleInv_rotate _ _ _
  have e₂ : triangleInv r (A ^ 2) (z 4).1 (z 2).1 (z 3).1 =
      triangleInv r (A ^ 2) (z 2).1 (z 3).1 (z 4).1 := triangleInv_rotate _ _ _
  have e₃ : triangleInv r (A ^ 2) (z 0).1 (z 5).1 (z 4).1 =
      triangleInv r (A ^ 2) (z 0).1 (z 4).1 (z 5).1 :=
    (triangleInv_swap _ _ _).trans (triangleInv_rotate _ _ _)
  rw [tetraSquare, e₁, e₂, e₃]
  split_ifs with h
  · have h₀ : Admissible r (z 0).1 (z 1).1 (z 2).1 := h 0
    have h₁ : Admissible r (z 0).1 (z 4).1 (z 5).1 := h 1
    have h₂ : Admissible r (z 1).1 (z 3).1 (z 5).1 := h 2
    have h₃ : Admissible r (z 2).1 (z 3).1 (z 4).1 := h 3
    rw [triangleInv_eq hr A h₀, triangleInv_eq hr A h₁, triangleInv_eq hr A h₂,
      triangleInv_eq hr A h₃, tetrahedronTerm, if_pos, ← tet_eq_other]
    · simp only [div_eq_mul_inv, mul_inv]
      ring
    · simp only [Admissible, Canon.IsAdmissibleSextuple, Canon.IsAdmissibleTriple,
        Nat.even_iff] at h₀ h₁ h₂ h₃ ⊢
      omega
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have h' := triangleInv_eq_zero hr (A ^ 2) hi
    fin_cases i
    · rw [show triangleInv r (A ^ 2) (z 0).1 (z 1).1 (z 2).1 = 0 from h']
      simp
    · rw [show triangleInv r (A ^ 2) (z 0).1 (z 4).1 (z 5).1 = 0 from h']
      simp
    · rw [show triangleInv r (A ^ 2) (z 1).1 (z 3).1 (z 5).1 = 0 from h']
      simp
    · rw [show triangleInv r (A ^ 2) (z 2).1 (z 3).1 (z 4).1 = 0 from h']
      simp

/-- The unit `exp (πi/r)` is a square root of `exp (2πi/r)`. -/
theorem levelRoot_sq (r : ℕ) : levelRoot r ^ 2 = turaevViroRoot r := by
  refine Units.ext ?_
  simp only [levelRoot, turaevViroRoot, Units.val_pow_eq_pow_val, Units.val_mk0,
    ← Complex.exp_nat_mul, Complex.expPrimitiveRoot]
  congr 1
  push_cast
  ring

/-- **The same at `q = exp (2πi/r)`**: the square of the quantum `6j`-symbol. -/
theorem tetraSquare_turaevViroRoot (hr : Odd r) (hr3 : 3 ≤ r) (z : Fin 6 → Colour r) :
    tetraSquare (turaevViroRoot r) z =
      if ∀ i, Admissible r (z (cornerStrands i).1).1 (z (cornerStrands i).2.1).1
        (z (cornerStrands i).2.2).1
      then turaevViroSixJSymbol r (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1 ^ 2 else 0 := by
  have hz (i : Fin 6) : (z i).1 ∈ turaevViroColors r := by
    obtain ⟨n, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (z i).2
    rw [Finset.mem_Iic] at h1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h2⟩
    rw [Nat.even_iff] at h2
    change (z i).1 < _
    omega
  rw [← levelRoot_sq, tetraSquare_eq_ite (by omega)]
  split_ifs with h
  swap
  · rfl
  exact (turaevViroSixJSymbol_sq hr hr3 (levelRoot_sq r)
    (isAdmissibleTuraevViroTriple (h 0) (hz _) (hz _) (hz _))
    (isAdmissibleTuraevViroTriple (h 2) (hz _) (hz _) (hz _))
    (isAdmissibleTuraevViroTriple (h 1) (hz _) (hz _) (hz _))
    (isAdmissibleTuraevViroTriple (h 3) (hz _) (hz _) (hz _))).symm

variable {g : ℕ} (D : FundamentalShadowLink g)

variable {M : Type} [TopologicalSpace M] (hM : Manifold3.IsExterior D.link M)

include hM

/-- An exterior of the link is connected. -/
theorem connectedSpace_exterior : ConnectedSpace M := by
  obtain ⟨e⟩ := hM.nonempty_interior_homeomorph D.isClosedManifold_space
  have hX := hM.isTopologicalManifold D.isClosedManifold_space
  have := FundamentalShadowLink.connectedSpace_linkCompl D
  have := e.symm.surjective.connectedSpace e.symm.continuous
  have hd := TopManifold.dense_compl_boundary_of_forall_exists_chart hX.exists_halfSpace_chart
  exact connectedSpace_iff_univ.2 (hd.closure_eq ▸ (isConnected_iff_connectedSpace.2 this).closure)

/-- No fibre of a tube around a component lies in the link, so the link is not open. -/
theorem not_isOpen_link : ¬ IsOpen D.link := by
  intro ho
  obtain ⟨n, ν, hν, hL, -⟩ := hM.exists_tubes
  obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe (D.strand ⟨0, D.pos⟩ 0)
  obtain ⟨⟨i, u, w⟩, rfl : w = 0, hx⟩ := hL.ge x.2
  have hf : Continuous fun z : ℂ => ν (i, u, z) := hν.continuous.comp (by fun_prop)
  have h0 : (fun z : ℂ => ν (i, u, z)) ⁻¹' D.link = {0} := by
    ext z
    rw [Set.mem_preimage, ← hL, hν.injective.mem_set_image]
    rfl
  exact not_isOpen_singleton (0 : ℂ) (h0 ▸ ho.preimage hf)

/-- An exterior of the link has a boundary. -/
theorem nonempty_boundary_exterior : (TopManifold.boundary 3 M).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  obtain ⟨e⟩ := hM.nonempty_interior_homeomorph D.isClosedManifold_space
  have := D.compactSpace_space
  have := hM.compactSpace
  have := D.isClosedManifold_space.t2Space
  have hc : CompactSpace ↥(TopManifold.boundary 3 M)ᶜ := by
    rw [h, Set.compl_empty]
    exact isCompact_iff_compactSpace.1 isCompact_univ
  have hl : IsCompact D.linkᶜ := isCompact_iff_compactSpace.2 e.compactSpace
  exact not_isOpen_link D hM (isClosed_compl_iff.1 hl.isClosed)

open Classical in
/-- **The state sum of a fundamental shadow link** in the proofs is the official Turaev–Viro
invariant of its complement, computed on any triangulation of any exterior of the link, up to the
factors of the vertices and of the second Betti number of the complement. -/
theorem invariantOdd_eq_shadowSum (hr : Odd r) (hr3 : 3 ≤ r) (T : GluedTetrahedra M)
    [Fintype (ConnectedComponents D.link)] :
    T.invariantOdd r = vertexFactor (turaevViroRoot r) r ^ g *
      shadowSum r (turaevViroRoot r) D * 2 ^ Module.finrank (ZMod 2)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of ↥D.linkᶜ)) := by
  have hq := levelRoot_sq r
  have hp := isPrimitiveRoot_levelRoot hr3
  have hr2 : IsPrimitiveRoot (((levelRoot r ^ 2 : ℂˣ) : ℂ) ^ 2) r := by
    rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff]
    exact (hp.pow (by omega) rfl).pow_of_coprime 2 ((Nat.coprime_two_left).2 hr)
  have hX := hM.isTopologicalManifold D.isClosedManifold_space
  have hc : T.numClosedComponents = 0 := by
    have := connectedSpace_exterior D hM
    obtain ⟨x, hx⟩ := nonempty_boundary_exterior D hM
    rw [hX.boundary_eq_other, ← T.truncationTriangles_eq_manifoldBoundary hX.toOther] at hx
    have : IsEmpty {C : ConnectedComponents M //
        ∀ x : M, ConnectedComponents.mk x = C → x ∉ T.truncationTriangles} :=
      ⟨fun C => C.2 x (Subsingleton.elim _ _) hx⟩
    exact Nat.card_of_isEmpty
  have hb : Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) =
      Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
          (TopCat.of ↥D.linkᶜ)) := by
    obtain ⟨e⟩ := hM.nonempty_interior_homeomorph D.isClosedManifold_space
    have := D.compactSpace_space
    have := hM.compactSpace
    obtain ⟨h, -⟩ := FarTopology.CG.exists_homotopyEquiv_boundary_compl hX
    exact (AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
      (ModuleCat.of (ZMod 2) (ZMod 2)) 2 (h.symm.trans e.toHomotopyEquiv)).finrank_eq
  rw [T.invariantOdd_eq_two_zpow_mul hr hr3 hq, hb, hc, Nat.cast_zero, sub_zero, zpow_natCast,
    show T.invariantSO3 r (levelRoot r) = T.turaevViroSO3 r (levelRoot r) from rfl,
    ← Published.Links.OctahedralSum.octahedralSum_eq D hM T hr hr3 hp,
    octahedralSum_eq_pow_mul_shadowSum hr hr3 hr2 D, hq, mul_comm]

end Published3.Links.ShadowLinkSum
