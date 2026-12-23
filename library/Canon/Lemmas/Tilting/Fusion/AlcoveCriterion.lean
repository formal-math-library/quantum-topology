/-
The alcove criterion for the dimension of an indecomposable tilting module, for every order.
-/
import Canon.Lemmas.RootSystem.AlcoveWalls
import Canon.Lemmas.RootSystem.Walls.Reflection
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.General.SimpleWeyl
import Canon.Lemmas.Tilting.General.SummandNegligible
import Canon.Lemmas.Tilting.Linkage.Singular
import Canon.Lemmas.Tilting.Spherical

/-!
# The alcove criterion, for every order

Let `C` be the Cartan datum of a simple Lie algebra, `ζ = s ^ D` a unit of a field of
characteristic zero (`D` the index of the datum) and `ℓ` the order of `ζ ^ 2`.  An
indecomposable tilting module `T(x)` of dominant highest weight `x` has nonzero dimension in the
pivotal category of the tilting modules exactly when `x` lies in the Weyl alcove at `ℓ`, as
soon as the alcove contains `0`; both cases of the alcove are covered.

* `Tilting.dim_ne_zero_of_mem_alcove`: in the alcove `T(x)` is the Weyl module of `x`, whose
  dimension is the quotient of Weyl's products at `x + ρ` and at `ρ`.
* `Tilting.id_mem_negligible_of_not_mem_alcove_of`: outside the alcove the identity of `T(x)`
  is negligible.  If `x + ρ` lies on a wall, Weyl's product vanishes at `x + ρ`; if not, `T(x)`
  is a direct summand of `T(a) ⊗ T(γ)` with `a + ρ` on a wall, which is the walk over the
  alcoves, taken here as the hypothesis `hwalk`.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- On an indecomposable tilting module whose highest weight `x` lies in the Weyl alcove, the
trace of `K_{-2ρ}`, times Weyl's product at `ρ`, is Weyl's product at `x + ρ`: the module is the
Weyl module of `x`, which is simple. -/
theorem trace_K_neg_twoRho_mul_qWeylProduct_of_mem_alcove (hC : C.IsSimple) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : IsIndecomposableTilting C (s ^ C.index) x M) :
    LinearMap.trace k M.V
        (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho))) *
      C.qWeylProduct (s ^ C.index) C.rho = C.qWeylProduct (s ^ C.index) (x + C.rho) := by
  have hxd : C.IsDominant x := C.isDominant_of_mem_alcove hx
  have hsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx
  have hch := character_of_isIndecomposableTilting_of_isSimple C s hC.1 hxd
    (isTilting_weylModule_of_isSimple C (s ^ C.index) hC.1 hxd hsimple) hsimple hM
  have h := trace_K_neg_twoRho_mul_qWeylProduct_of_character_eq_sum C (s ^ C.index) hC.1 M.ρ
    hM.1.1 (fun _ : Fin 1 => x) (by rw [hch, Fin.sum_univ_one])
  rwa [Fin.sum_univ_one] at h

variable [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
  [(isTilting C (s ^ C.index)).IsMonoidal]

/-- **In the alcove the dimension is not zero.**  The dimension, in the pivotal category of the
tilting modules, of an indecomposable tilting module whose highest weight lies in the Weyl
alcove is not zero. -/
theorem dim_ne_zero_of_mem_alcove (hC : C.IsSimple) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    PivotalCategoryB.dim T ≠ 0 := by
  have htr := trace_K_neg_twoRho_mul_qWeylProduct_of_mem_alcove C s hC hx hT
  have hne := C.qWeylProduct_add_rho_ne_zero_of_mem_alcove (s ^ C.index) hC hx
  rw [PivotalCategoryB.dim,
    RestrictedUq.leftTrace_eq_smul C (s ^ C.index) (isTilting C (s ^ C.index))]
  have h1 : Hopf.quantumTraceB T.obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho)) (𝟙 T : T ⟶ T).hom.1 =
      LinearMap.trace k T.obj.V
        (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho))) :=
    congrArg _ (LinearMap.comp_id _)
  rw [h1]
  refine smul_ne_zero (fun h0 => hne ?_)
    (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C (s ^ C.index) _)
  rw [← htr, h0, zero_mul]

/-- **Outside the alcove the identity is negligible.**  Let the Weyl alcove contain `0`.  Over
an algebraically closed field, the identity of an indecomposable tilting module of dominant
highest weight `x` outside the alcove is a negligible morphism of the tilting modules.  If
`x + ρ` lies on a wall, Weyl's product vanishes at `x + ρ`; if not, the module is a direct
summand of `T(a) ⊗ T(γ)` for a dominant weight `a` with `a + ρ` on a wall (`hwalk`, the walk
over the alcoves), and the negligible morphisms are a tensor ideal. -/
theorem id_mem_negligible_of_not_mem_alcove_of [IsAlgClosed k]
    [IsSpherical (isTilting C (s ^ C.index)).FullSubcategory] (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hwalk : ∀ {x : I → ℤ}, C.IsDominant x → C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x →
      x ∉ C.alcove (orderOf ((s ^ C.index) ^ 2)) →
      ∀ {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))},
        IsIndecomposableTilting C (s ^ C.index) x T →
        ∃ (a γ β : I → ℤ) (n : ℤ)
          (Ta Tγ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
          C.IsDominant a ∧ C.IsWallAt (orderOf ((s ^ C.index) ^ 2)) β n ∧
          C.corootPairing β (a + C.rho) = n ∧
          IsIndecomposableTilting C (s ^ C.index) a Ta ∧
          IsIndecomposableTilting C (s ^ C.index) γ Tγ ∧
          Nonempty (Ta ⊗ Tγ ≅ Hopf.FDRep.prod T R))
    {x : I → ℤ} (hx : C.IsDominant x) (hxa : x ∉ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C (s ^ C.index)).FullSubcategory).hom T T := by
  have hρ : C.qWeylProduct (s ^ C.index) C.rho ≠ 0 := by
    have h := C.qWeylProduct_add_rho_ne_zero_of_mem_alcove (s ^ C.index) hC h0
    rwa [zero_add] at h
  by_cases hq : C.qWeylProduct (s ^ C.index) (x + C.rho) = 0
  · exact id_mem_negligible_of_qWeylProduct_eq_zero C s hT hq hρ
  · have hreg : C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x :=
      C.isRegularAt_iff_forall_not_dvd_form.2
        ((C.qWeylProduct_ne_zero_iff (s ^ C.index) hC.1 _).1 hq)
    obtain ⟨a, γ, β, n, Ta, Tγ, R, -, hβ, han, hTa, hTγ, ⟨e⟩⟩ := hwalk hx hreg hxa hT
    have hqa : C.qWeylProduct (s ^ C.index) (a + C.rho) = 0 := by
      by_contra hne
      exact C.isRegularAt_iff_forall_not_dvd_form.2
        ((C.qWeylProduct_ne_zero_iff (s ^ C.index) hC.1 _).1 hne) β n hβ han
    exact id_mem_negligible_of_iso_prod C (s ^ C.index) (T := T) (M := ⟨Ta, hTa.1⟩)
      (N := ⟨Tγ, hTγ.1⟩) e
      (id_mem_negligible_of_qWeylProduct_eq_zero C s (T := ⟨Ta, hTa.1⟩) hTa hqa hρ)

end Tilting
