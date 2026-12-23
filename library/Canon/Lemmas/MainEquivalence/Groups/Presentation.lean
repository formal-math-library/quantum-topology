import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.MainEquivalence.Groups.Words
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning

/-!
# Homomorphisms from a reductive group

A connected reductive group is presented by its torus and the root vectors of the simple roots and
their negatives: a homomorphism of the torus to any affine group, with tangent vectors of that group
which have the brackets of the root vectors, is the restriction of exactly one homomorphism.

## Main definitions and results

* `MainEquivalence.weightRep`: a representation of the second group as a weighted representation.
* `MainEquivalence.exists_isHom_weightRep`: weighted representations are representations of the
  reductive group.
* `MainEquivalence.existsUnique_bialgHom`: the homomorphism.
-/

noncomputable section

open RootPairing Set HopfAlgebra WithConv

universe u

namespace MainEquivalence

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {ι X Y : Type u} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {b : P.Base} {ψ : H' →ₐc[k] AddMonoidAlgebra k X} {e f : b.support → PointDerivation k H'}

open Classical in
/-- The representation of the based root datum on a representation of a group with a torus and
vectors that have the brackets of root vectors. -/
def weightRep (he : ∀ l i, ⁅torusLie ψ l, e i⁆ = l (P.root i) • e i)
    (hf : ∀ l i, ⁅torusLie ψ l, f i⁆ = -(l (P.root i)) • f i)
    (hef : ∀ i j, ⁅e i, f j⁆ = if i = j then torusLie ψ (corootMap k P i) else 0)
    (M : FDComod k H') : Base.WeightRep k b M where
  wt := FDComod.weightSpace ψ M
  e i := M.lieAction (e i)
  f i := M.lieAction (f i)
  iSupIndep_wt := FDComod.iSupIndep_weightSpace ψ M
  iSup_wt := FDComod.iSup_weightSpace ψ M
  e_mem i μ x hx := M.mem_weightSpace_of_forall_torusLie fun l ↦ by
    rw [TriangularFrame.lieAction_torusLie_apply M l (he l i) hx, map_add]
  f_mem i μ x hx := M.mem_weightSpace_of_forall_torusLie fun l ↦ by
    rw [TriangularFrame.lieAction_torusLie_apply M l (hf l i) hx, map_sub, sub_eq_add_neg]
  comm i j μ x hx := by
    rw [← TriangularFrame.lieAction_lie_apply, hef]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, M.lieAction_torusLie_of_mem hx, corootMap_apply]
    · rw [if_neg h, if_neg h, map_zero, LinearMap.zero_apply]

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [Module.Finite ℤ X] [P.IsReduced]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- **Weighted representations are representations of the group**, with the same weight spaces and
root vectors. -/
theorem exists_isHom_weightRep (hH : IsReductive k H) (F : TriangularFrame φ b) {V : Type u}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Base.WeightRep k b V) :
    ∃ (N : FDComod k H) (g : V ≃ₗ[k] N), ρ.IsHom (F.weightRep N) g := by
  have := Fintype.ofFinite ι
  have : Algebra.Smooth k H := hH.1
  have hconn : ConnectedSpace (PrimeSpectrum (b.FunctionRing k)) := Base.FunctionRing.connectedSpace
  let T := Base.FunctionRing.triangularFrame k b
  obtain ⟨Θ, ⟨hΘt, hΘe, hΘf⟩, -⟩ := F.existsUnique_bialgEquiv T (AddEquiv.refl X)
    (Equiv.refl b.support) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hH T.isReductive
  let N₀ := Base.FunctionRing.toComod ρ.isWeighted_toModule
  let N := N₀.restrict (Θ : b.FunctionRing k →ₐc[k] H).toCoalgHom
  have hN : ∀ ξ η, (∀ a, PointDerivation.toForm k H ξ (Θ a) =
      PointDerivation.toForm k (b.FunctionRing k) η a) → N.lieAction ξ = N₀.lieAction η := by
    intro ξ η h
    refine LinearMap.ext fun x ↦ ?_
    show TensorProduct.rid k V ((PointDerivation.toForm k H ξ).lTensor V
      ((Θ : b.FunctionRing k →ₐc[k] H).toCoalgHom.toLinearMap.lTensor V (N₀.coact x))) =
        TensorProduct.rid k V ((PointDerivation.toForm k _ η).lTensor V (N₀.coact x))
    rw [← LinearMap.lTensor_comp_apply, show PointDerivation.toForm k H ξ ∘ₗ
      (Θ : b.FunctionRing k →ₐc[k] H).toCoalgHom.toLinearMap = PointDerivation.toForm k _ η from
        LinearMap.ext h]
  refine ⟨N, LinearEquiv.refl k V, fun μ x hx ↦ ?_, fun i x ↦ ?_, fun i x ↦ ?_⟩
  · refine N.mem_weightSpace_of_forall_torusLie fun l ↦ ?_
    rw [hN _ _ (hΘt l)]
    exact FDComod.lieAction_torusLie_of_mem _
      (Base.FunctionRing.mem_weightSpace_toComod _ (ρ.wt_le_weightVectors μ hx)) l
  · refine (LinearMap.congr_fun ((hN _ _ (hΘe i)).trans ?_) x).symm
    exact (Base.FunctionRing.lieAction_toComod ρ.isWeighted_toModule _).trans (ρ.toModule_genE i)
  · refine (LinearMap.congr_fun ((hN _ _ (hΘf i)).trans ?_) x).symm
    exact (Base.FunctionRing.lieAction_toComod ρ.isWeighted_toModule _).trans (ρ.toModule_genF i)

open Classical in
/-- **A connected reductive group is presented by its torus and its simple root vectors.** -/
theorem existsUnique_bialgHom (hH : IsReductive k H) (F : TriangularFrame φ b)
    (ψ : H' →ₐc[k] AddMonoidAlgebra k X) (e f : b.support → PointDerivation k H')
    (he : ∀ l i, ⁅torusLie ψ l, e i⁆ = l (P.root i) • e i)
    (hf : ∀ l i, ⁅torusLie ψ l, f i⁆ = -(l (P.root i)) • f i)
    (hef : ∀ i j, ⁅e i, f j⁆ = if i = j then torusLie ψ (corootMap k P i) else 0) :
    ∃! Φ : H' →ₐc[k] H, φ.comp Φ = ψ ∧ (∀ i, PointDerivation.map Φ (F.e i) = e i) ∧
      ∀ i, PointDerivation.map Φ (F.f i) = f i := by
  have : Algebra.Smooth k H := hH.1
  let v := Sum.elim (torusLie φ) (Sum.elim F.e F.f)
  let v' := Sum.elim (torusLie ψ) (Sum.elim e f)
  let K : Submodule k H' :=
    { carrier := {a' | ∃ a : H, ∀ c, (wordDistribution v c).ofConv a =
        (wordDistribution v' c).ofConv a'}
      zero_mem' := ⟨0, fun c ↦ by simp⟩
      add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, fun c ↦ by simp [hx c, hy c]⟩
      smul_mem' := fun r _ ⟨x, hx⟩ ↦ ⟨r • x, fun c ↦ by simp [hx c]⟩ }
  obtain ⟨Φ, hΦ⟩ := exists_bialgHom_of_forall_exists v v' F.lieSpan_generators fun a' ↦ by
    obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a'
    obtain ⟨N, g, hg⟩ := exists_isHom_weightRep hH F (weightRep he hf hef M)
    refine (show a' ∈ K from (iSup_le fun η ↦ ?_ : FDComod.coeffSpan M ≤ K) hM)
    rintro _ ⟨x, rfl⟩
    refine ⟨_, fun c ↦ (wordDistribution_coeffMap v' v g ?_ η x c).symm⟩
    rintro (l | i | i) y
    · refine LinearMap.congr_fun ((weightRep he hf hef M).hom_ext
        (g := g.toLinearMap ∘ₗ M.lieAction (torusLie ψ l))
        (g' := N.lieAction (torusLie φ l) ∘ₗ g.toLinearMap) fun μ z hz ↦ ?_) y
      show g (M.lieAction (torusLie ψ l) z) = N.lieAction (torusLie φ l) (g z)
      rw [M.lieAction_torusLie_of_mem hz, map_smul]
      exact (N.lieAction_torusLie_of_mem (hg.wt_mem μ z hz) l).symm
    · exact hg.map_e i y
    · exact hg.map_f i y
  have hΦ' : ∀ s a, PointDerivation.toForm k H (v s) (Φ a) =
      PointDerivation.toForm k H' (v' s) a := fun s a ↦ by simpa using hΦ (FreeAlgebra.ι k s) a
  refine ⟨Φ, ⟨eq_of_forall_characterForm_eq fun l a ↦ hΦ' (.inl l) a, fun i ↦
    PointDerivation.ext fun a ↦ (PointDerivation.toForm_map _ _ _).trans (hΦ' (.inr (.inl i)) a),
    fun i ↦ PointDerivation.ext fun a ↦
      (PointDerivation.toForm_map _ _ _).trans (hΦ' (.inr (.inr i)) a)⟩, fun Ψ hΨ ↦ ?_⟩
  refine eq_of_forall_toForm_eq v v' F.lieSpan_generators ?_ hΦ'
  rintro (l | i | i) a
  · exact (congrArg (characterForm l) (DFunLike.congr_fun hΨ.1 a) :)
  · exact (PointDerivation.toForm_map _ _ _).symm.trans
      (congrArg (fun ξ ↦ PointDerivation.toForm k H' ξ a) (hΨ.2.1 i))
  · exact (PointDerivation.toForm_map _ _ _).symm.trans
      (congrArg (fun ξ ↦ PointDerivation.toForm k H' ξ a) (hΨ.2.2 i))

end MainEquivalence
