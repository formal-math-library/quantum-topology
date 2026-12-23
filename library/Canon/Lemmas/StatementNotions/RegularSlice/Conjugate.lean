/-
Any two Kostant slices of a connected group are conjugate.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.Comodule.Biproduct
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SliceConjugate
import Canon.Lemmas.StatementNotions.RegularSlice.Kostant
import Canon.Lemmas.StatementNotions.Transporter.Eigenvectors

/-!
# The choice of a Kostant slice

Any two principal `sl₂`-triples in the Lie algebra of a connected semisimple group are conjugate.
So any two Kostant slices are carried to each other by the coadjoint action, and they have the same
bundles.

## Main results

* `StatementNotions.exists_adjoint_eq_of_isPrincipalSl2Triple`: principal triples are conjugate.
* `StatementNotions.exists_eq_coadjointImage`: Kostant slices are conjugate.
* `StatementNotions.isSliceBundle_iff_of_isKostantSlice`: a bundle of one Kostant slice is a bundle of
  every other.
-/

noncomputable section

open ComplexAlgebraicGroup FurtherTheory.KostantSection GarsideBaxter.MooreTachikawa HopfAlgebra
  LieAlgebra Module SatakeCategory WithConv

universe u

namespace StatementNotions

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The raising and the neutral element of an `sl₂`-triple determine the lowering element. -/
theorem eq_of_isSl2Triple {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {h e f f' : L} (t : IsSl2Triple h e f) (t' : IsSl2Triple h e f') :
    f = f' :=
  sub_eq_zero.1 (eq_zero_of_lie_f_lie_e (k := k) t (n := -1) (by norm_num)
    (sub_mem (f_mem_weightPiece t) (f_mem_weightPiece t'))
    (by rw [lie_sub, t.lie_e_f, t'.lie_e_f, sub_self, lie_zero]))

section Product

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The action of a linear form on a pair of elements. -/
theorem act_prod_mk (φ : H →ₗ[k] k) (M N : FDComod k H) (v : M) (w : N) :
    FDComod.act φ (M.prod N) (v, w) = (FDComod.act φ M v, FDComod.act φ N w) :=
  Prod.ext (LinearMap.congr_fun (FDComod.act_comm φ (M.prodFst N)) (v, w))
    (LinearMap.congr_fun (FDComod.act_comm φ (M.prodSnd N)) (v, w))

/-- The adjoint action carries `sl₂`-triples to `sl₂`-triples. -/
theorem isSl2Triple_adjoint {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
    (g : WithConv (H →ₐ[k] k)) : IsSl2Triple (lieAdjointRepresentation k H g h)
      (lieAdjointRepresentation k H g e) (lieAdjointRepresentation k H g f) := by
  have hg (x y : PointDerivation k H) :
      ⁅lieAdjointRepresentation k H g x, lieAdjointRepresentation k H g y⁆ =
        lieAdjointRepresentation k H g ⁅x, y⁆ := (PointDerivation.adjoint_bracket g.ofConv x y).symm
  refine ⟨fun h0 ↦ t.h_ne_zero ?_, ?_, ?_, ?_⟩
  · exact ((lieAdjointRepresentation k H).apply_bijective g).1 (h0.trans (map_zero _).symm)
  · rw [hg, t.lie_e_f]
  · rw [hg, t.lie_h_e_nsmul, map_nsmul]
  · rw [hg, t.lie_h_f_nsmul, map_neg, map_nsmul]

end Product

section Triple

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f e' h' f' : PointDerivation k H}
  (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- An element that commutes with a principal triple is zero. -/
theorem eq_zero_of_lie_e_of_lie_h {x : PointDerivation k H} (hex : ⁅e, x⁆ = 0) (hhx : ⁅h, x⁆ = 0) :
    x = 0 := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame t he
  obtain ⟨z, rfl⟩ : x ∈ LinearMap.range (PointDerivation.map φ).toLinearMap := by
    rw [← hF.weightPiece_zero, mem_weightPiece_halfNeutral, hhx, Int.cast_zero, mul_zero, zero_smul]
  obtain ⟨c, hc, rfl⟩ := hF.exists_eq_sum
  have := Fintype.ofFinite ι
  have h0 (i) (hi : i ∈ b.support) : characterDifferential (R.root i) z = 0 := by
    have h1 := linearIndependent_iff'.1 F.linearIndependent_rootVec b.support
      (fun i ↦ c i * characterDifferential (R.root i) z) ?_ i hi
    · exact (mul_eq_zero.1 h1).resolve_left (hc i hi)
    · rw [← lie_skew, neg_eq_zero, lie_sum] at hex
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hex
      rw [lie_smul, mul_smul]
      exact congrArg _ (F.lie_map_rootVec z i).symm
  obtain ⟨l, rfl⟩ := exists_torusVector_eq z
  rw [eq_of_forall_root F (x := torusVector k X l) (y := 0) fun i ↦ ?_, map_zero]
  obtain ⟨a, -, -, ha⟩ := b.exists_root_eq_sum_int i
  rw [characterDifferential_torusVector, map_zero, ha, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [map_zsmul, ← characterDifferential_torusVector, h0 j hj, smul_zero]

/-- The brackets of `h` with the centraliser of `e` are all of the centraliser. -/
theorem exists_lie_h_eq {w : PointDerivation k H} (hw : ⁅e, w⁆ = 0) :
    ∃ x : PointDerivation k H, ⁅e, x⁆ = 0 ∧ ⁅x, h⁆ = w := by
  have hK (x) (hx : x ∈ LinearMap.ker (ad k (PointDerivation k H) e)) :
      -ad k (PointDerivation k H) h x ∈ LinearMap.ker (ad k (PointDerivation k H) e) := by
    have hx' : ⁅e, x⁆ = 0 := hx
    rw [LinearMap.mem_ker, map_neg, ad_apply, ad_apply, leibniz_lie, hx', lie_zero, add_zero,
      ← lie_skew e h, t.lie_h_e_nsmul, neg_lie, nsmul_lie, hx', smul_zero, neg_zero, neg_zero]
  let T := (-(ad k (PointDerivation k H) h : Module.End k (PointDerivation k H))).restrict hK
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx ↦
    Subtype.ext (eq_zero_of_lie_e_of_lie_h t he x.2 (neg_eq_zero.1 (congrArg Subtype.val hx)))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hT ⟨w, hw⟩
  exact ⟨x, x.2, (lie_skew _ _).symm.trans (congrArg Subtype.val hx)⟩

/-- An invariant function has the same value at a principal nilpotent element and at zero. -/
theorem apply_e_eq_apply_zero {P : PointDerivation k H → k}
    (hP : P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions) : P e = P 0 := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y, rfl, hF⟩ := exists_isPrincipalFrame t he
  have h1 := hF.apply_e_add_map t hasExponentials_adjointRepresentation hP 0
  rwa [map_zero, add_zero] at h1

/-- Two principal triples with the same raising element are conjugate. -/
theorem exists_adjoint_eq_neutral (t' : IsSl2Triple h' e f') :
    ∃ g, lieAdjointRepresentation k H g e = e ∧ lieAdjointRepresentation k H g h = h' := by
  let A := adjointComodule k H
  let K := LinearMap.ker (ad k (PointDerivation k H) e)
  have hA (ξ x y : PointDerivation k H) :
      FDComod.lieAction (A.prod A) ξ (x, y) = (⁅ξ, x⁆, ⁅ξ, y⁆) :=
    (act_prod_mk _ A A x y).trans
      (congrArg₂ Prod.mk (lieAction_adjointComodule ξ x) (lieAction_adjointComodule ξ y))
  have hξe {ξ : PointDerivation k H} (hξ : ξ ∈ K) : ⁅ξ, e⁆ = 0 := by
    rw [← lie_skew, show ⁅e, ξ⁆ = 0 from hξ, neg_zero]
  have hv {h f : PointDerivation k H} (t : IsSl2Triple h e f) : ∀ w ∈ Submodule.prod ⊥ K,
      ∃ ξ ∈ K, FDComod.lieAction (A.prod A) ξ (e, h) = w := by
    rintro ⟨_, w⟩ ⟨rfl, hw⟩
    obtain ⟨ξ, hξ, rfl⟩ := exists_lie_h_eq t he hw
    exact ⟨ξ, hξ, (hA ξ e h).trans (congrArg₂ Prod.mk (hξe hξ) rfl)⟩
  have hlie0 (ξ : PointDerivation k H) : ⁅ξ, (0 : PointDerivation k H)⁆ = 0 := lie_zero ξ
  have hK {ξ w : PointDerivation k H} (hξ : ξ ∈ K) (hw : ⁅ξ, ⁅e, w⁆⁆ = 0) : ⁅ξ, w⁆ ∈ K := by
    rw [LinearMap.mem_ker, ad_apply, leibniz_lie, show ⁅e, ξ⁆ = 0 from hξ, zero_lie, hw, add_zero]
  have heh {h f : PointDerivation k H} (t : IsSl2Triple h e f) : ⁅e, h⁆ = -(2 • e) := by
    rw [← lie_skew, t.lie_h_e_nsmul]
  obtain ⟨g, hg⟩ := exists_pointAct_eq (M := A.prod A) (s := K) (W := Submodule.prod ⊥ K)
    (v := (e, h)) (v' := (e, h'))
    (by
      rintro ξ hξ ⟨_, w⟩ ⟨rfl, hw⟩
      exact Set.mem_of_eq_of_mem (hA ξ 0 w) ⟨hlie0 ξ, hK hξ ((congrArg _ hw).trans (hlie0 ξ))⟩)
    (fun ξ hξ ↦ Set.mem_of_eq_of_mem (hA ξ e h) ⟨hξe hξ, hK hξ (by
      rw [heh t, lie_neg, lie_nsmul, hξe hξ, smul_zero, neg_zero])⟩) (hv t) (hv t')
    ⟨sub_self e, by
      show ⁅e, h' - h⁆ = 0
      rw [lie_sub, heh t, heh t', sub_self]⟩
  have h1 := (act_prod_mk _ A A e h).symm.trans hg
  exact ⟨g, (convAction_adjointComodule_point g.ofConv e).symm.trans (congrArg Prod.fst h1),
    (convAction_adjointComodule_point g.ofConv h).symm.trans (congrArg Prod.snd h1)⟩

/-- **Any two principal triples are conjugate.** -/
theorem exists_adjoint_eq_triple (t' : IsSl2Triple h' e' f')
    (he' : finrank k (LinearMap.ker (ad k (PointDerivation k H) e')) =
      rank k (PointDerivation k H)) :
    ∃ g, lieAdjointRepresentation k H g e = e' ∧ lieAdjointRepresentation k H g h = h' ∧
      lieAdjointRepresentation k H g f = f' := by
  let ρ := lieAdjointRepresentation k H
  obtain ⟨g, s, hs, hg⟩ := exists_adjoint_eq_add t he he'.le
  have hs0 : s = 0 := (existsUnique_slice t he e).unique ⟨hs, fun P hP ↦ by
    rw [← hg, hP.2, apply_e_eq_apply_zero t he hP, apply_e_eq_apply_zero t' he' hP]⟩
    ⟨lie_zero f, fun P _ ↦ by rw [add_zero]⟩
  rw [hs0, add_zero] at hg
  have t₁ := isSl2Triple_adjoint t' g
  rw [hg] at t₁
  obtain ⟨g', he₁, hh₁⟩ := exists_adjoint_eq_neutral t he t₁
  have t₂ := isSl2Triple_adjoint t g'
  rw [he₁, hh₁] at t₂
  have hf₁ : ρ g' f = ρ g f' := eq_of_isSl2Triple (k := k) t₂ t₁
  have key {x x' : PointDerivation k H} (h : ρ g' x = ρ g x') : ρ (g⁻¹ * g') x = x' := by
    rw [map_mul, Module.End.mul_apply, h, Representation.inv_self_apply]
  exact ⟨g⁻¹ * g', key (he₁.trans hg.symm), key hh₁, key hf₁⟩

end Triple

variable {G : ComplexAlgebraicGroup} [ConnectedSpace (PrimeSpectrum G.functions)]

/-- `ComplexAlgebraicGroup.IsPrincipalSl2Triple`: **any two principal triples are conjugate**, in
particular any two principal nilpotent elements. -/
theorem exists_adjoint_eq_of_isPrincipalSl2Triple [IsSemisimple ℂ G.LieAlg]
    {e h f e' h' f' : G.LieAlg} (t : IsPrincipalSl2Triple e h f)
    (t' : IsPrincipalSl2Triple e' h' f') : ∃ a : G.Point, PointDerivation.adjoint a e = e' ∧
      PointDerivation.adjoint a h = h' ∧ PointDerivation.adjoint a f = f' := by
  obtain ⟨g, hg⟩ := exists_adjoint_eq_triple t.1 t.2 t'.1 t'.2
  exact ⟨g.ofConv, hg⟩

variable {S S' : Set (Dual ℂ (PointDerivation ℂ G.functions))}

/-- `ComplexAlgebraicGroup.IsKostantSlice`: **any two Kostant slices are conjugate** under the
coadjoint action of the connected group. -/
theorem exists_eq_coadjointImage (hS : IsKostantSlice S) (hS' : IsKostantSlice S') :
    ∃ a : G.Point, S' = (fun ν ↦ ν ∘ₗ PointDerivation.adjoint a) '' S := by
  obtain ⟨_, e, h, f, t, rfl⟩ := hS
  obtain ⟨_, e', h', f', t', rfl⟩ := hS'
  obtain ⟨a, rfl, rfl, rfl⟩ := exists_adjoint_eq_of_isPrincipalSl2Triple t t'
  have ha := (lieAdjointRepresentation ℂ G.functions).apply_bijective (toConv a)
  have hκ (x : G.LieAlg) : killingForm ℂ G.LieAlg (PointDerivation.adjoint a x) =
      killingForm ℂ G.LieAlg x ∘ₗ PointDerivation.adjoint ((toConv a)⁻¹).ofConv :=
    LinearMap.ext fun y ↦ FurtherTheory.GinzburgKazhdan.killingForm_adjoint_apply (toConv a) x y
  refine ⟨((toConv a)⁻¹).ofConv, Set.ext fun ν ↦ ?_⟩
  rw [mem_kostantSlice_iff, ha.2.exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, (mem_kostantSlice_iff t).2 ⟨v, ha.1 ?_, rfl⟩, ?_⟩
    · exact (PointDerivation.adjoint_bracket a f v).trans (hv.trans (map_zero _).symm)
    · exact (hκ _).symm.trans (congrArg _ (map_add _ e v))
  · rintro ⟨_, hν, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_kostantSlice_iff t).1 hν
    refine ⟨v, (PointDerivation.adjoint_bracket a f v).symm.trans ?_, ?_⟩
    · rw [hv, map_zero]
    · exact (hκ _).symm.trans (congrArg _ (map_add _ e v))

/-- `HamiltonianAlgebra.IsSliceBundle`: **a bundle of one Kostant slice is a bundle of every
other**, so it does not depend on the choice of the principal nilpotent element. -/
theorem isSliceBundle_iff_of_isKostantSlice (hS : IsKostantSlice S) (hS' : IsKostantSlice S')
    {Z : HamiltonianAlgebra fun _ : Unit ↦ G} :
    HamiltonianAlgebra.IsSliceBundle S Z ↔ HamiltonianAlgebra.IsSliceBundle S' Z := by
  have key {S S' : Set (Dual ℂ (PointDerivation ℂ G.functions))} (hS : IsKostantSlice S)
      (hS' : IsKostantSlice S') (hZ : HamiltonianAlgebra.IsSliceBundle S Z) :
      HamiltonianAlgebra.IsSliceBundle S' Z := by
    obtain ⟨a, rfl⟩ := exists_eq_coadjointImage hS hS'
    exact isSliceBundle_coadjointImage hZ a hS'
  exact ⟨key hS hS', key hS' hS⟩

end StatementNotions
