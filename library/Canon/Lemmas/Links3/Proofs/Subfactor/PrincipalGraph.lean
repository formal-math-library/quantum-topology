import Canon.Lemmas.Links3.Proofs.Subfactor.JonesTower
import Canon.Lemmas.Links3.Proofs.Subfactor.PrincipalPart
import Canon.Lemmas.Links3.Proofs.Subfactor.StandardForm
import Canon.Lemmas.Subfactor.FiniteIndexConverse

/-!
# Principal graphs and finite depth by bimodules and by Jones towers

The official principal graph of an inclusion `N ⊆ M` of factors of type II₁ has irreducible
bimodules as its vertices. Some proofs read the principal graph in a Jones tower of a subfactor `P`
of a factor without a Hilbert space: the vertices are classes of projections in the higher relative
commutants. When `P` is a copy of `N ⊆ M`, the two graphs are isomorphic, and `P` has finite depth
exactly when the subalgebra `P` has finite depth in the official sense.

## Main results

* `Published3.Links.isPrincipalGraph_iff_jonesTower`: the principal graphs.
* `Published3.Links.hasFiniteDepth_iff_isFiniteDepth`: finite depth.
-/

namespace Published3.Links

open Subfactor VonNeumannAlgebra
open Canon.FiniteVonNeumannAlgebra (tr)
open scoped ComplexOrder

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {M' : Type v} [CStarAlgebra M']
  [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
  {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra} {P : Canon.Subfactor M'}

/-- The principal graph of a Jones tower of `P` and the graph of new projections in a Jones tower of
`N ⊆ M` are isomorphic, when `P` is a copy of `N ⊆ M`. -/
theorem exists_equiv_principalGraphOfTower {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {t : B →ₗ[ℂ] ℂ}
    (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x)) (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P)
    (hT : IsJonesTower N M T e t) (S : P.JonesTower) :
    ∃ f : ProjectionVertex (fun k => relativeCommutant (T 0) (T k)) e ≃ S.principalGraph.V,
      f (principalGraphOfTower hT).base = S.principalGraph.base ∧
      ∀ x y, S.principalGraph.mult (f x) (f y) = (principalGraphOfTower hT).adj x y := by
  obtain ⟨ψ, hinj, hψT, hψι, hψe, hψt⟩ := exists_starAlgHom_of_isJonesTower hτ hθ hP hT S
  have hmem := fun k X => mem_higherRelativeCommutant_iff_relativeCommutant hinj hψT hψι
    (Nat.zero_le k) X
  let E : ∀ k, S.evenRow k ≃⋆ₐ[ℂ] relativeCommutant (T 0) (T k) := fun k =>
    StarAlgEquiv.ofBijective (((ψ k).comp (S.higherRelativeCommutant (Nat.zero_le k)).subtype
      ).codRestrict _ fun X => (hmem k X).1 X.2)
      ⟨fun X Y h => Subtype.ext (hinj k (congrArg Subtype.val h)), fun y => by
        obtain ⟨X, hX⟩ := (hψT k _).1 (Tower.mem_of_mem_relativeCommutant y.2)
        exact ⟨⟨X, (hmem k X).2 (hX ▸ y.2)⟩, Subtype.ext hX⟩⟩
  have hsymm : ∀ k y, ψ k ((E k).symm y).1 = y.1 := fun k y =>
    congrArg Subtype.val ((E k).apply_symm_apply y)
  have : ∀ k, FiniteDimensional ℂ (relativeCommutant (T 0) (T k)) := fun k =>
    have := S.finiteDimensional_evenRow k
    LinearEquiv.finiteDimensional (E k).toAlgEquiv.toLinearEquiv
  have ha := hT.isAlgebraic
  have hmono : ∀ k, relativeCommutant (T 0) (T k) ≤ relativeCommutant (T 0) (T (k + 1)) :=
    fun k x hx => Tower.mem_relativeCommutant_of_le le_rfl (ha.mono k) hx
  have he : ∀ k, e (k + 1) ∈ relativeCommutant (T 0) (T (k + 2)) := fun k =>
    Tower.mem_relativeCommutant_iff.2 ⟨ha.e_mem k, fun s hs =>
      (ha.e_commute k (ha.mono_le (Nat.zero_le k) hs)).symm⟩
  have hι : ∀ k (x : relativeCommutant (T 0) (T k)), S.commutantIncl (Nat.zero_le k)
      ((E k).symm x) = (E (k + 1)).symm ⟨x.1, hmono k x.2⟩ := fun k x =>
    Subtype.ext (hinj (k + 1) ((hψι k _).trans
      ((hsymm k x).trans (hsymm (k + 1) ⟨x.1, hmono k x.2⟩).symm)))
  have hproj : ∀ k, (E (k + 2)).symm ⟨e (k + 1), he k⟩ = S.commutantProj (Nat.zero_le k) :=
    fun k => Subtype.ext (hinj (k + 2) ((hsymm (k + 2) ⟨e (k + 1), he k⟩).trans (hψe k).symm))
  delta Canon.Subfactor.JonesTower.principalGraph Canon.Subfactor.principalGraph
  refine exists_equiv_principalPart (A := S.evenRow) (fun k => S.commutantProj (Nat.zero_le k))
    (fun k => S.commutantIncl (Nat.zero_le k)) (fun k => (E k).symm) (S.isMinimalProjection_one 0)
    (isMinimalProjection_one_of_isJonesTower hT) t (fun k x hx hx0 => ?_) ha.e_zero he hmono hι
    hproj
  obtain ⟨r, hr, hxr⟩ :=
    ha.tr_star_mul_self_pos k x (Tower.mem_of_mem_relativeCommutant hx) hx0
  exact hxr.symm ▸ Complex.zero_lt_real.2 hr

/-- **Principal graphs.** Let `P` be a copy of the inclusion `N ⊆ M` of factors of type II₁, traces
included. A pointed graph is the official principal graph of `N ⊆ M` exactly when some bijection of
the vertices makes it the principal graph of a Jones tower of `P`. -/
theorem isPrincipalGraph_iff_jonesTower (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (S : P.JonesTower) {V : Type w}
    (Γ : PointedGraph V) :
    N.IsPrincipalGraph M Γ ↔ ∃ f : V ≃ S.principalGraph.V, f Γ.base = S.principalGraph.base ∧
      ∀ x y, S.principalGraph.mult (f x) (f y) = Γ.adj x y := by
  have hfin := (SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex hN hM hNM hτ hθ hP).2
    S.hasFiniteIndex
  obtain ⟨U, d, -, -, hJ⟩ := exists_isJonesTower_union hN hM hNM hτ hfin θ hθ P hP S
  obtain ⟨f, hf, hf'⟩ := exists_equiv_principalGraphOfTower hτ hθ hP hJ S
  rw [SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hJ Γ]
  refine ⟨fun ⟨g, hg, hg'⟩ => ⟨g.trans f, ?_, fun x y => ?_⟩,
    fun ⟨g, hg, hg'⟩ => ⟨g.trans f.symm, ?_, fun x y => ?_⟩⟩
  · rw [Equiv.trans_apply, hg, hf]
  · rw [Equiv.trans_apply, Equiv.trans_apply, hf', hg']
  · rw [Equiv.trans_apply, hg, ← hf, f.symm_apply_apply]
  · rw [← hf', Equiv.trans_apply, Equiv.trans_apply, f.apply_symm_apply, f.apply_symm_apply, hg']

/-- **Finite depth.** A subfactor `P` of a II₁ factor without a Hilbert space has finite depth
exactly when the subalgebra `P` has finite depth in the official sense. -/
theorem hasFiniteDepth_iff_isFiniteDepth (P : Canon.Subfactor M') :
    P.HasFiniteDepth ↔ IsFiniteDepth P.toStarSubalgebra.toSubalgebra := by
  obtain ⟨N, M, τ, θ, hN, hM, hNM, hτ, hθ, hP⟩ := exists_standardForm P
  have hindex := SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex hN hM hNM hτ hθ hP
  have halg : ∀ {V : Type} (Γ : PointedGraph V),
      Subfactor.IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ ↔
        Subfactor.IsPrincipalGraph P.toStarSubalgebra.toSubalgebra Γ := fun Γ =>
    isPrincipalGraph_iff_of_algEquiv (M' := ↥M.toSubalgebra) θ.toAlgEquiv hP Γ
  constructor
  · rintro ⟨hf, S, hS⟩
    obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin S.principalGraph.V
    let Γ : PointedGraph (Fin n) :=
      { adj := fun i j => S.principalGraph.mult (g.symm i) (g.symm j)
        adj_comm := fun i j => S.principalGraph.mult_comm _ _
        base := g S.principalGraph.base }
    have hΓ : N.IsPrincipalGraph M Γ :=
      (isPrincipalGraph_iff_jonesTower hN hM hNM hτ hθ hP S Γ).2
        ⟨g.symm, g.symm_apply_apply _, fun _ _ => rfl⟩
    exact ⟨Fin n, inferInstance, Γ, (halg Γ).1 hΓ.2.2.2.2⟩
  · rintro ⟨V, hV, Γ, hΓ⟩
    have hΓ' := (halg Γ).2 hΓ
    have hfin := jonesIndex_ne_top_of_finite_comap hM.1 hNM hτ hΓ'.1.1
    obtain ⟨S⟩ := P.nonempty_jonesTower (hindex.1 hfin)
    obtain ⟨f, -⟩ := (isPrincipalGraph_iff_jonesTower hN hM hNM hτ hθ hP S Γ).1
      ⟨hN, hM, hNM, hfin, hΓ'⟩
    exact ⟨hindex.1 hfin, S, f.finite_iff.1 hV⟩

end Published3.Links
