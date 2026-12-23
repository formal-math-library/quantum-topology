/-
An automorphism of a group with a root decomposition can be moved by a point to fix a frame.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.CartanConjugate
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootExponentials
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootReflection
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.RootDatum.HighestWeight.PositiveCone
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Conjugacy of frames under automorphisms

Let `G = Spec H` have a root decomposition for a torus and a triangular frame for a base. An
automorphism of `G` is, up to conjugation by a point, one that maps the torus into itself, permutes
the simple roots and fixes the sum of the simple root vectors: conjugacy of Cartan subalgebras
moves the torus back, the reflections of the `sl₂`-triples move the positive roots back, and a
point of the torus rescales the root vectors, as the multiplicative group of an algebraically
closed field is divisible.

## Main results

* `HopfAlgebra.RootDecomposition.exists_isRootSpanned`: the torus is root-spanned.
* `HopfAlgebra.TriangularFrame.exists_pointConjugation_reflection`: the simple reflections.
* `HopfAlgebra.TriangularFrame.exists_pointConjugation_smul`: rescaling.
* `HopfAlgebra.TriangularFrame.exists_trans_fixing`: the normal form.
-/

noncomputable section

open Module WithConv

universe u

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- An injective endomorphism of a Lie algebra carries root-spanned subspaces to root-spanned
ones. -/
theorem IsRootSpanned.map [FiniteDimensional K L] {c : Submodule K L} {m : ℕ} {e : Fin m → L}
    {α : Fin m → Dual K c} (hc : IsRootSpanned c e α) (D : L →ₗ⁅K⁆ L)
    (hD : Function.Injective D) :
    ∃ α', IsRootSpanned (c.map D.toLinearMap) (D ∘ e) α' := by
  let E := Submodule.equivMapOfInjective D.toLinearMap hD c
  have hE : ∀ h : c.map D.toLinearMap, D (E.symm h : L) = h := fun h =>
    congrArg Subtype.val (E.apply_symm_apply h)
  refine ⟨fun l => α l ∘ₗ E.symm.toLinearMap,
    ⟨fun h l => ?_, fun h h' => ?_, fun l h => hc.ne_zero l (LinearMap.ext fun x => ?_), ?_⟩⟩
  · rw [Function.comp_apply, ← hE h, ← LieHom.map_lie, hc.lie_eq, map_smul]
    simp [E]
  · rw [← hE h, ← hE h', ← LieHom.map_lie, hc.lie_eq_zero, map_zero]
  · simpa using LinearMap.congr_fun h (E x)
  · have hsurj : LinearMap.range D.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hD)
    rw [Set.range_comp, ← LieHom.coe_toLinearMap, ← Submodule.map_span, ← Submodule.map_sup,
      hc.sup_eq_top, Submodule.map_top, hsurj]

end LieAlgebra

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base)

/-- The members of the cone of the simple roots are sums of lists of simple roots. -/
theorem exists_rootSum_eq_of_mem_closure {x : X}
    (hx : x ∈ AddSubmonoid.closure (P.root '' b.support)) : ∃ w, b.rootSum w = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨[⟨i, hi⟩], by simp⟩
  | zero => exact ⟨[], b.rootSum_nil⟩
  | add y z _ _ hy hz =>
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := hz
    exact ⟨v ++ w, b.rootSum_append v w⟩

/-- An additive map with positive values on the simple roots is positive on their nonempty
sums. -/
theorem pos_rootSum (h : X →+ ℤ) (hh : ∀ i : b.support, 0 < h (P.root i)) :
    ∀ {w : List b.support}, w ≠ [] → (w.length : ℤ) ≤ h (b.rootSum w)
  | [], hw => absurd rfl hw
  | [i], _ => by simpa using Int.add_one_le_iff.2 (hh i)
  | i :: j :: w, _ => by
    have := pos_rootSum h hh (w := j :: w) (by simp)
    have := hh i
    rw [rootSum_cons, map_add, List.length_cons]
    push_cast
    omega

variable [Fintype ι] [P.IsReduced]

/-- The height of a weight as an additive map. -/
def heightHom : X →+ ℤ :=
  (P.toLinearMap.flip b.flip.twoRho).toAddMonoidHom

/-- The height of a simple root is two. -/
theorem heightHom_root (i : b.support) : b.heightHom (P.root i) = 2 :=
  b.toLinearMap_root_twoRho_flip i.2

/-- The positive roots are those of positive height. -/
theorem isPos_iff_heightHom_pos (i : ι) : b.IsPos i ↔ 0 < b.heightHom (P.root i) := by
  have key : ∀ j, b.IsPos j → 0 < b.heightHom (P.root j) := fun j hj => by
    obtain ⟨w, hw⟩ := b.exists_rootSum_eq_of_mem_closure (b.root_mem_closure_of_isPos hj)
    have hne : w ≠ [] := fun h => P.ne_zero j (by rw [← hw, h, rootSum_nil])
    rw [← hw]
    refine lt_of_lt_of_le ?_
      (b.pos_rootSum b.heightHom (fun k => by rw [heightHom_root]; omega) hne)
    exact_mod_cast List.length_pos_iff.2 hne
  refine ⟨key i, fun h => ?_⟩
  let := P.indexNeg
  by_contra hi
  have h2 : 0 < b.heightHom (P.root (P.reflectionPerm i i)) :=
    key (-i) ((IsPos.neg_iff_not b i).2 hi)
  rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg] at h2
  omega

variable {b}

/-- An additive automorphism of the characters that permutes the roots and gives every simple root
positive height permutes the simple roots. -/
theorem exists_equiv_of_forall_pos (f : X ≃+ X) (hf : ∀ i, ∃ j, f (P.root i) = P.root j)
    (hpos : ∀ i : b.support, 0 < b.heightHom (f (P.root i))) :
    ∃ σ : b.support ≃ b.support, ∀ i : b.support, f (P.root i) = P.root (σ i) := by
  choose ρ hρ using hf
  have hρinj : Function.Injective ρ := fun i j h =>
    P.root.injective (f.injective (by rw [hρ, hρ, h]))
  have hρpos : ∀ {i}, b.IsPos i → b.IsPos (ρ i) := fun {i} hi => by
    obtain ⟨w, hw⟩ := b.exists_rootSum_eq_of_mem_closure (b.root_mem_closure_of_isPos hi)
    have hne : w ≠ [] := fun h => P.ne_zero i (by rw [← hw, h, rootSum_nil])
    rw [isPos_iff_heightHom_pos, ← hρ, ← hw]
    refine lt_of_lt_of_le ?_ (b.pos_rootSum (b.heightHom.comp f.toAddMonoidHom) hpos hne)
    exact_mod_cast List.length_pos_iff.2 hne
  let ρ' : {i // b.IsPos i} → {i // b.IsPos i} := fun i => ⟨ρ i.1, hρpos i.2⟩
  have hρ' : Function.Surjective ρ' := Finite.injective_iff_surjective.1 fun i j h =>
    Subtype.ext (hρinj (congrArg Subtype.val h))
  have hsimple : ∀ t : b.support, ∃ i : b.support, f (P.root i) = P.root t := fun t => by
    obtain ⟨⟨i, hi⟩, hit⟩ := hρ' ⟨t, b.isPos_of_mem_support t.2⟩
    obtain ⟨w, hw⟩ := b.exists_rootSum_eq_of_mem_closure (b.root_mem_closure_of_isPos hi)
    have hit' : ρ i = t := congrArg Subtype.val hit
    have hft : f (P.root i) = P.root t := by rw [hρ, hit']
    rcases w with _ | ⟨j, _ | ⟨j', w⟩⟩
    · exact absurd (by rw [← hw, rootSum_nil]) (P.ne_zero i)
    · exact ⟨j, by rw [← hft, ← hw, rootSum_cons, rootSum_nil, add_zero]⟩
    · exfalso
      have h2 : b.heightHom (f (P.root i)) = 2 := by rw [hft, heightHom_root]
      obtain ⟨p, hp⟩ := b.exists_rootSum_eq_of_mem_closure
        (b.root_mem_closure_of_isPos (hρpos (b.isPos_of_mem_support j.2)))
      obtain ⟨q, hq⟩ := b.exists_rootSum_eq_of_mem_closure
        (b.root_mem_closure_of_isPos (hρpos (b.isPos_of_mem_support j'.2)))
      have hhj : 2 ≤ b.heightHom (f (P.root j)) := by
        have := hpos j
        rw [hρ, ← hp, heightHom, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply,
          b.rootSum_height] at this ⊢
        omega
      have hrest := b.pos_rootSum (b.heightHom.comp f.toAddMonoidHom) hpos (w := j' :: w) (by simp)
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hrest
      rw [← hw, rootSum_cons, map_add, map_add] at h2
      rw [List.length_cons] at hrest
      push_cast at hrest
      omega
  choose τ hτ using hsimple
  have hτinj : Function.Injective τ := fun s t h =>
    Subtype.ext (P.root.injective (by rw [← hτ s, ← hτ t, h]))
  refine ⟨(Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)).symm, fun i => ?_⟩
  conv_lhs =>
    rw [← (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)).apply_symm_apply i]
  exact hτ _

end RootPairing.Base

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y] [Fintype ι] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] [Module.Finite ℤ X]
  [CharZero k] in
/-- The eigenvalues of the brackets with the torus move along the characters. -/
theorem lie_torusLie_map {a : H →ₐc[k] H} {f : X ≃+ X}
    (hf : ∀ x, φ (a x) = AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x))
    {ξ : PointDerivation k H} {x : X} (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l x • ξ)
    (l : X →+ k) :
    ⁅torusLie φ l, PointDerivation.map a ξ⁆ = l (f.symm x) • PointDerivation.map a ξ := by
  have hl : (l.comp f.symm.toAddMonoidHom).comp f.toAddMonoidHom = l :=
    AddMonoidHom.ext fun y => by simp
  have h := congrArg (PointDerivation.map a) (hξ (l.comp f.symm.toAddMonoidHom))
  rwa [LieHom.map_lie, map_torusLie_of_mapDomain hf, hl, map_smul] at h

namespace RootDecomposition

variable (F : RootDecomposition φ P)

include F

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Finite ℤ X] in
/-- The Lie algebra of the torus is root-spanned. -/
theorem exists_isRootSpanned : ∃ (m : ℕ) (e : Fin m → PointDerivation k H)
    (α : Fin m → Dual k (LinearMap.range (torusLieHom φ))),
    LieAlgebra.IsRootSpanned (LinearMap.range (torusLieHom φ)) e α := by
  let E := LinearEquiv.ofInjective (torusLieHom φ) (torusLieHom_injective φ F.surjective)
  have hE : ∀ h, torusLie φ (E.symm h) = (h : PointDerivation k H) := fun h =>
    congrArg Subtype.val (E.apply_symm_apply h)
  let q := (Fintype.equivFin ι).symm
  refine ⟨_, F.rootVec ∘ q, fun l =>
    { toFun := fun h => E.symm h (P.root (q l))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }, fun h l => ?_, fun h h' => ?_, fun l hl => ?_, ?_⟩
  · rw [← hE h]
    exact F.lie_torus _ _
  · rw [← hE h, ← hE h', lie_torusLie_torusLie]
  · obtain ⟨m, hm⟩ := FDComod.exists_apply_ne (k := k) (P.ne_zero (q l))
    refine hm ?_
    have := LinearMap.congr_fun hl (E m)
    simpa using this
  · rw [q.surjective.range_comp, sup_comm]
    exact F.span_eq_top

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Finite ℤ X] in
/-- An automorphism given on the torus by a map of characters permutes the roots. -/
theorem exists_root_eq {a : H ≃ₐc[k] H} {f : X ≃+ X}
    (hf : ∀ x, φ (a x) = AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x)) (i : ι) :
    ∃ j, f (P.root i) = P.root j := by
  have hπ : ∀ i, ∃ j, f.symm (P.root i) = P.root j := fun i => by
    rcases F.eigen_cases (x := f.symm (P.root i))
      (fun h => F.rootVec_ne_zero i (map_injective a (h.trans (map_zero _).symm)))
      (lie_torusLie_map (a := (a : H →ₐc[k] H)) hf fun l => F.lie_torus l i) with
      ⟨h, -⟩ | ⟨j, hj, -⟩
    · exact absurd (f.symm.injective (h.trans (map_zero _).symm)) (P.ne_zero i)
    · exact ⟨j, hj.symm⟩
  choose π hπ using hπ
  have : Function.Surjective π := Finite.injective_iff_surjective.1 fun p q h =>
    P.root.injective (f.symm.injective (by rw [hπ, hπ, h]))
  obtain ⟨j, rfl⟩ := this i
  exact ⟨j, by rw [← hπ, AddEquiv.apply_symm_apply]⟩

end RootDecomposition

namespace TriangularFrame

variable {b : P.Base} (T : TriangularFrame φ b)

include T

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Fintype ι] in
/-- The root vectors of a frame are nonzero. -/
theorem e_ne_zero (i : b.support) : T.e i ≠ 0 := fun h => by
  have h1 := T.lie_e_f i i
  rw [h, zero_lie, if_pos rfl] at h1
  have h2 := DFunLike.congr_fun (torusLieHom_injective φ T.surjective
    ((torusLieHom_apply φ _).trans (h1.symm.trans (map_zero (torusLieHom φ)).symm))) (P.root i)
  rw [corootMap_apply, P.root_coroot'_eq_pairing, P.pairing_same] at h2
  simp at h2

omit [Fintype ι] in
/-- A point conjugates by a simple reflection on the torus. -/
theorem exists_pointConjugation_reflection (i : b.support) : ∃ w : H →ₐ[k] k, ∀ x,
    φ (pointConjugationEquiv w x) = AddMonoidAlgebra.mapDomainBialgHom k
      (P.reflection i).toLinearMap.toAddMonoidHom (φ x) := by
  have h2 : corootMap k P i (P.root i) = 2 := by
    rw [corootMap_apply, P.root_coroot'_eq_pairing, P.pairing_same]
    simp
  have hhe : ⁅torusLie φ (corootMap k P i), T.e i⁆ = (2 : k) • T.e i := by rw [T.lie_torus_e, h2]
  have hhf : ⁅torusLie φ (corootMap k P i), T.f i⁆ = -((2 : k) • T.f i) := by
    rw [T.lie_torus_f, h2, neg_smul]
  have he := exists_iterate_invariantDerivation_eq_zero (two_ne_zero' k) hhe
  have hf := exists_iterate_invariantDerivation_eq_zero (neg_ne_zero.2 (two_ne_zero' k))
    (hhf.trans (neg_smul _ _).symm)
  refine ⟨reflectionPoint (T.e i) (T.f i) he hf, ?_⟩
  set w := reflectionPoint (T.e i) (T.f i) he hf
  have hD : ∀ l : X →+ k, PointDerivation.map (pointConjugationEquiv w : H →ₐc[k] H)
      (torusLie φ l) = torusLie φ (l.comp (P.reflection i).toLinearMap.toAddMonoidHom) :=
    fun l => by
    rw [map_pointConjugationEquiv, lieAdjointRepresentation_apply, ofConv_toConv,
      adjoint_reflectionPoint he hf (h := torusLie φ (corootMap k P i)) (a := l (P.root i))
        (by rw [T.lie_e_f, if_pos rfl]) hhe hhf (T.lie_torus_e l i)
        (by rw [T.lie_torus_f, neg_smul])]
    rw [← torusLieHom_apply, ← torusLieHom_apply, ← torusLieHom_apply, ← map_smul, ← map_sub]
    congr 1
    refine AddMonoidHom.ext fun x => ?_
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul, corootMap_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      P.reflection_apply, map_sub, map_zsmul, zsmul_eq_mul]
    ring
  obtain ⟨f, hf'⟩ := exists_mapDomain_of_map_mem T.surjective
    (pointConjugationEquiv w : H →ₐc[k] H) fun l => ⟨_, (hD l).symm⟩
  have : f = (P.reflection i).toLinearMap.toAddMonoidHom :=
    eq_of_forall_torusLie_eq (k := k) T.surjective fun l => by
      rw [← map_torusLie_of_mapDomain hf', hD]
  exact this ▸ hf'

omit [Fintype ι] in
/-- A point of the torus rescales the simple root vectors by given nonzero factors and conjugates
trivially on the torus. -/
theorem exists_pointConjugation_smul (c : b.support → k) (hc : ∀ i, c i ≠ 0) :
    ∃ t : H →ₐ[k] k, (∀ x, φ (pointConjugationEquiv t x) = φ x) ∧
      ∀ i, PointDerivation.map (pointConjugationEquiv t : H →ₐc[k] H) (T.e i) = c i • T.e i := by
  classical
  let _ : RootableBy kˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : k) (Nat.pos_of_ne_zero hn)
    have hw0 : w ≠ 0 := fun h => z.ne_zero (by rw [← hw, h, zero_pow hn])
    exact ⟨Units.mk0 w hw0, Units.ext (by simpa using hw)⟩
  let _ : RootableBy kˣ ℤ := Group.rootableByIntOfRootableByNat kˣ
  let _ : DivisibleBy (Additive kˣ) ℤ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn => RootableBy.surjective_pow kˣ ℤ hn
  have hli : LinearIndependent ℤ fun j : b.support => P.root j :=
    b.linearIndepOn_root
  obtain ⟨s, hs⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (Fintype.linearCombination ℤ (fun j : b.support => P.root j)).toAddMonoidHom
    hli.fintypeLinearCombination_injective
    (Fintype.linearCombination ℤ
      (fun j : b.support => Additive.ofMul (Units.mk0 (c j) (hc j)))).toAddMonoidHom
  let S : Multiplicative X →* k := (Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft s)
  refine ⟨(AddMonoidAlgebra.lift k k X S).comp (φ : H →ₐ[k] AddMonoidAlgebra k X), ?_⟩
  set t := (AddMonoidAlgebra.lift k k X S).comp (φ : H →ₐ[k] AddMonoidAlgebra k X)
  have hAd : ∀ {ξ : PointDerivation k H} {α : X}, (∀ l, ⁅torusLie φ l, ξ⁆ = l α • ξ) →
      PointDerivation.map (pointConjugationEquiv t : H →ₐc[k] H) ξ =
        S (Multiplicative.ofAdd α) • ξ := fun {ξ α} hξ => by
    rw [map_pointConjugationEquiv, lieAdjointRepresentation_apply, ofConv_toConv]
    exact (convAction_adjointComodule_point t ξ).symm.trans
      (BorelTorus.act_torusPoint (mem_weightSpace_adjointComodule_iff.2 hξ))
  refine ⟨?_, fun i => ?_⟩
  · have hD : ∀ l : X →+ k, PointDerivation.map (pointConjugationEquiv t : H →ₐc[k] H)
        (torusLie φ l) = torusLie φ l := fun l => by
      rw [hAd (α := 0) fun m => by rw [lie_torusLie_torusLie, map_zero, zero_smul], ofAdd_zero,
        map_one, one_smul]
    obtain ⟨f, hf⟩ := exists_mapDomain_of_map_mem T.surjective
      (pointConjugationEquiv t : H →ₐc[k] H) fun l => ⟨l, (hD l).symm⟩
    have hfid : f = AddMonoidHom.id X := eq_of_forall_torusLie_eq (k := k) T.surjective fun l => by
      rw [← map_torusLie_of_mapDomain hf, hD]
      rfl
    intro x
    have := hf x
    rwa [hfid, AddMonoidAlgebra.mapDomainBialgHom_id] at this
  · rw [hAd fun l => T.lie_torus_e l i]
    congr 1
    have h1 := DFunLike.congr_fun hs (Pi.single i (1 : ℤ))
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Fintype.linearCombination_apply_single, one_smul] at h1
    simp [S, h1]

variable [P.IsReduced] (F : RootDecomposition φ P)

include F

/-- An automorphism is moved by a point to one that keeps the torus and gives the simple roots
positive height. -/
theorem exists_trans_pos (a : H ≃ₐc[k] H) : ∃ (g : H →ₐ[k] k) (f : X ≃+ X),
    (∀ x, φ ((pointConjugationEquiv g).trans a x) =
      AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x)) ∧
      ∀ i : b.support, 0 < b.heightHom (f (P.root i)) := by
  classical
  obtain ⟨m, e, α, hc⟩ := F.exists_isRootSpanned
  obtain ⟨α', hc'⟩ := hc.map (PointDerivation.map (a : H →ₐc[k] H)) (map_injective a)
  obtain ⟨g₀, hg₀⟩ := hc'.exists_map_eq hasExponentials_adjointRepresentation
    (fun g x y => by
      rw [lieAdjointRepresentation_apply, lieAdjointRepresentation_apply, lieAdjointRepresentation_apply]
      exact PointDerivation.adjoint_bracket g.ofConv x y) hc
  obtain ⟨f₀, hf₀⟩ := exists_addEquiv_of_map_eq F.surjective
    ((pointConjugationEquiv g₀.ofConv).trans a) fun l => by
      rw [show ((pointConjugationEquiv g₀.ofConv).trans a : H →ₐc[k] H) =
        (a : H →ₐc[k] H).comp (pointConjugationEquiv g₀.ofConv : H →ₐc[k] H) from rfl, map_comp,
        map_pointConjugationEquiv, toConv_ofConv]
      exact hg₀ _ ⟨_, ⟨l, rfl⟩, rfl⟩
  suffices key : ∀ n g (f : X ≃+ X), (∀ x, φ ((pointConjugationEquiv g).trans a x) =
      AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x)) →
      (Finset.univ.filter fun i => b.IsPos i ∧ b.heightHom (f (P.root i)) ≤ 0).card = n →
      ∃ (g : H →ₐ[k] k) (f : X ≃+ X), (∀ x, φ ((pointConjugationEquiv g).trans a x) =
        AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x)) ∧
        ∀ i : b.support, 0 < b.heightHom (f (P.root i)) from key _ _ f₀ hf₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g f hf hn
    by_cases hall : ∀ i : b.support, 0 < b.heightHom (f (P.root i))
    · exact ⟨g, f, hf, hall⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨w, hw⟩ := T.exists_pointConjugation_reflection i
    let f' : X ≃+ X := (P.reflection i).toAddEquiv.trans f
    have hf' : ∀ x, φ ((pointConjugationEquiv (toConv w * toConv g).ofConv).trans a x) =
        AddMonoidAlgebra.mapDomainBialgHom k f'.toAddMonoidHom (φ x) := fun x => by
      rw [← pointConjugationEquiv_trans]
      have h := hf (pointConjugationEquiv w x)
      rw [hw, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom] at h
      exact h
    refine ih _ (hn ▸ ?_) _ f' hf' rfl
    set N := Finset.univ.filter fun j => b.IsPos j ∧ b.heightHom (f (P.root j)) ≤ 0
    have hiN : (i : ι) ∈ N := by simp [N, hi, b.isPos_of_mem_support i.2]
    refine lt_of_le_of_lt (Finset.card_le_card_of_injOn (P.reflectionPerm i) ?_
      (P.reflectionPerm i).injective.injOn) (Finset.card_erase_lt_of_mem hiN)
    intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    have hfj : b.heightHom (f (P.root (P.reflectionPerm i j))) ≤ 0 := by
      rw [P.root_reflectionPerm]
      exact hj.2
    have hne : j ≠ i := by
      rintro rfl
      rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, map_neg] at hfj
      have h0 : b.heightHom (f (P.root (i : ι))) ≠ 0 := by
        obtain ⟨p, hp⟩ := F.exists_root_eq hf i
        rw [hp]
        intro h0
        have h1 := (b.isPos_iff_heightHom_pos p).not.2 (by omega)
        let := P.indexNeg
        have h2 : 0 < b.heightHom (P.root (P.reflectionPerm p p)) :=
          (b.isPos_iff_heightHom_pos (-p)).1 ((RootPairing.Base.IsPos.neg_iff_not b p).2 h1)
        rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, h0] at h2
        omega
      omega
    have hmem := b.reflectionPerm_mem_pos_erase i.2 (j := j)
      (by simp [hj.1, hne])
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [Finset.mem_coe, Finset.mem_erase, N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmem.1, hmem.2, hfj⟩

/-- **The normal form of an automorphism**: after conjugation by a point it keeps the torus,
permutes the simple roots and fixes the sum of the simple root vectors. -/
theorem exists_trans_fixing [Fintype b.support] (a : H ≃ₐc[k] H) :
    ∃ (g : H →ₐ[k] k) (f : X ≃+ X) (σ : b.support ≃ b.support),
      (∀ x, φ ((pointConjugationEquiv g).trans a x) =
        AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x)) ∧
      (∀ i : b.support, f (P.root i) = P.root (σ i)) ∧
      PointDerivation.map ((pointConjugationEquiv g).trans a : H →ₐc[k] H) (∑ i, T.e i) =
        ∑ i, T.e i := by
  obtain ⟨g, f, hf, hpos⟩ := T.exists_trans_pos F a
  obtain ⟨σ, hσ⟩ := RootPairing.Base.exists_equiv_of_forall_pos f
    (fun i => F.exists_root_eq hf i) hpos
  set a' := (pointConjugationEquiv g).trans a with ha'
  have hline : ∀ i, ∃ c : k, c • T.e (σ.symm i) =
      PointDerivation.map (a' : H →ₐc[k] H) (T.e i) := fun i => by
    have hx : f.symm (P.root i) = P.root (σ.symm i) := by
      rw [AddEquiv.symm_apply_eq, hσ, Equiv.apply_symm_apply]
    have h1 := F.mem_span_rootVec (i := (σ.symm i : ι))
      (ξ := PointDerivation.map (a' : H →ₐc[k] H) (T.e i)) fun l => by
        rw [← hx]
        exact lie_torusLie_map (a := (a' : H →ₐc[k] H)) hf (fun l => T.lie_torus_e l i) l
    have h2 := F.mem_span_rootVec (i := (σ.symm i : ι)) (ξ := T.e (σ.symm i))
      fun l => T.lie_torus_e l _
    obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h2
    have hq0 : q ≠ 0 := fun h => T.e_ne_zero (σ.symm i) (by rw [← hq, h, zero_smul])
    exact ⟨p / q, by rw [← hp, ← hq, smul_smul, div_mul_cancel₀ p hq0]⟩
  choose c hc using hline
  have hc0 : ∀ i, c i ≠ 0 := fun i h => T.e_ne_zero i (map_injective a' (by
    rw [← hc, h, zero_smul, map_zero]))
  obtain ⟨t, ht, hte⟩ := T.exists_pointConjugation_smul (fun j => (c (σ j))⁻¹)
    fun j => inv_ne_zero (hc0 _)
  refine ⟨(toConv t * toConv g).ofConv, f, σ, fun x => ?_, hσ, ?_⟩
  · rw [← pointConjugationEquiv_trans]
    have h := hf (pointConjugationEquiv t x)
    rwa [ht] at h
  · rw [← pointConjugationEquiv_trans,
      show (((pointConjugationEquiv t).trans (pointConjugationEquiv g)).trans a : H →ₐc[k] H) =
        (a' : H →ₐc[k] H).comp (pointConjugationEquiv t : H →ₐc[k] H) from rfl, map_comp, map_sum,
      map_sum]
    refine Fintype.sum_equiv σ.symm _ _ fun i => ?_
    rw [← hc, map_smul, hte, smul_smul, Equiv.apply_symm_apply, mul_inv_cancel₀ (hc0 i), one_smul]

end TriangularFrame

end HopfAlgebra
