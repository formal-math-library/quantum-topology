import Canon.Lemmas.InfinityCat.CorepresentedTransports
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SectionLoops
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.OddGeneratorClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointReduction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.DerivedPointModel.PointSplitting

/-!
# The generating point of a derived point

The self-intersection of a point of the affine line is corepresented over `k ⊕ k[1]`, so its
points over `T ⊕ N[1]` are the transports of the corepresenting one along the maps given by
vectors of `N`.

## Main results

* `LanglandsSpectral.exists_generator_pointSelfIntersection`.
* `LanglandsSpectral.exists_transports_squareZeroShift_one`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat CommDGAlgCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open SSet (leftFibrations hoObj edgeClass)
open DirectSum (decompose)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- A corepresenting point moves along an invertible class. -/
theorem exists_isStronglyInitial_of_isIso_class {S : SSet.{u}} [SSet.Quasicategory S] {W : Over S}
    (hW : leftFibrations W.hom) {y : W.left _⦋0⦌} (hy : IsStronglyInitial y) {u v : S _⦋0⦌}
    (hyu : W.hom.app _ y = u) (a : hoObj u ⟶ hoObj v) [ha : IsIso a] :
    ∃ y', IsStronglyInitial y' ∧ W.hom.app _ y' = v := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨y', -, hy', hv, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible hW hy
    hyu e ((isInvertibleEdge_iff_isIso_class e).2 ha).nonempty_invStruct
  exact ⟨y', hy', hv⟩

section Map

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (c : A.obj.carrier)

/-- The map of underlying algebras given by a cycle of degree one. -/
def oddClassAlgHom (hc : c ∈ A.obj.deg 1) : TrivSqZeroExt k k →ₐ[k] A.obj.carrier :=
  TrivSqZeroExt.lift (Algebra.ofId k _) (LinearMap.toSpanSingleton k _ c)
    (fun a b => by
      have h : c * c = 0 := mul_self_eq_zero_of_odd (a := 1) odd_one hc
      simp [h])
    (fun r a => by
      change (r • a) • c = algebraMap k _ r * (a • c)
      rw [← Algebra.smul_def, smul_smul, smul_eq_mul])
    (fun r a => by
      change (MulOpposite.op r • a) • c = (a • c) * algebraMap k _ r
      rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul, op_smul_eq_smul, smul_eq_mul])

/-- Its values. -/
theorem oddClassAlgHom_apply (hc : c ∈ A.obj.deg 1) (x : TrivSqZeroExt k k) :
    oddClassAlgHom c hc x = algebraMap k _ x.fst + x.snd • c := by
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
  rw [oddClassAlgHom, map_add, TrivSqZeroExt.lift_apply_inl, TrivSqZeroExt.lift_apply_inr]
  rfl

/-- The map out of `k ⊕ k[1]` given by a cycle of degree one. -/
def oddClassMap (hc : c ∈ A.obj.deg 1) (hd : A.obj.d c = 0) : squareZeroShift k k k 1 ⟶ A :=
  ObjectProperty.homMk
    { toAlgHom := oddClassAlgHom c hc
      map_mem := fun {i x} hx => by
        refine (oddClassAlgHom_apply c hc x).symm ▸ add_mem ?_ ?_
        · by_cases h : i = 0
          · subst h
            exact SetLike.algebraMap_mem_graded A.obj.deg _
          · rw [hx.1 h, map_zero]
            exact zero_mem _
        · by_cases h : i = 1
          · subst h
            exact Submodule.smul_mem _ _ hc
          · rw [hx.2 h, zero_smul]
            exact zero_mem _
      map_d := fun x => by
        refine (map_zero (oddClassAlgHom c hc)).trans (Eq.symm ?_)
        refine (congrArg A.obj.d (oddClassAlgHom_apply c hc x)).trans ?_
        rw [map_add, map_smul, hd, smul_zero, add_zero, d_algebraMap] }

/-- Its values. -/
theorem oddClassMap_apply (hc : c ∈ A.obj.deg 1) (hd : A.obj.d c = 0) (x : TrivSqZeroExt k k) :
    (oddClassMap c hc hd).hom.toAlgHom x = algebraMap k _ x.fst + x.snd • c :=
  oddClassAlgHom_apply c hc x

end Map

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A field with one class of degree one.** An algebra with a point whose classes of degree zero
form a field, one generating class of degree one and no other classes is `k ⊕ k[1]`. -/
theorem isHomologyBijective_oddClassMap {P : CommDGAlgCat.{u} k}
    (g : P ⟶ CommDGAlgCat.ofAlgebra k k)
    (hfP : ∀ a ∈ homogeneousCycles P 0, a ∉ homogeneousBoundaries P 0 →
      ∃ a' ∈ homogeneousCycles P 0, a * a' - 1 ∈ homogeneousBoundaries P 0)
    (hvP : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → homogeneousCycles P n ≤ homogeneousBoundaries P n)
    {c : P.obj.carrier} (hc : c ∈ homogeneousCycles P 1) (hc₀ : c ∉ homogeneousBoundaries P 1)
    (hgen : ∀ b ∈ homogeneousCycles P 1, ∃ a ∈ homogeneousCycles P 0,
      b - c * a ∈ homogeneousBoundaries P 1) :
    IsHomologyBijective (oddClassMap c hc.1 hc.2) := by
  classical
  let ψ : P.obj.carrier →ₐ[k] k := g.hom.toAlgHom
  have hψd : ∀ b, ψ (P.obj.d b) = 0 := fun b => g.hom.map_d b
  -- classes of degree zero are scalars
  have h0 : ∀ y ∈ homogeneousCycles P 0, ∃ b, P.obj.d b = y - algebraMap k _ (ψ y) := by
    intro y hy
    have hy' : y - algebraMap k _ (ψ y) ∈ homogeneousCycles P 0 :=
      ⟨sub_mem hy.1 (SetLike.algebraMap_mem_graded P.obj.deg _), LinearMap.mem_ker.2 (by
        rw [map_sub, show P.obj.d y = 0 from hy.2, d_algebraMap, sub_zero])⟩
    by_contra hb
    obtain ⟨a', -, b, -, hb'⟩ := hfP _ hy' fun ⟨b, _, h⟩ => hb ⟨b, h⟩
    refine one_ne_zero (α := k) (neg_eq_zero.1 ?_)
    rw [← hψd b, hb']
    simp
  have hj : ∀ i, ∀ y ∈ homogeneousCycles P i, ∃ x b,
      (oddClassMap c hc.1 hc.2).hom.toAlgHom x + P.obj.d b = y := by
    intro i y hy
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨b, hb⟩ := h0 y hy
      refine ⟨(TrivSqZeroExt.inl (ψ y) : TrivSqZeroExt k k), b, ?_⟩
      refine (congrArg (· + _) (oddClassMap_apply c hc.1 hc.2 _)).trans ?_
      rw [hb]
      simp
    by_cases hi1 : i = 1
    · subst hi1
      obtain ⟨a, ha, w, -, hw⟩ := hgen y hy
      obtain ⟨b, hb⟩ := h0 a ha
      refine ⟨(TrivSqZeroExt.inr (ψ a) : TrivSqZeroExt k k), w - c * b, ?_⟩
      refine (congrArg (· + _) (oddClassMap_apply c hc.1 hc.2 _)).trans ?_
      rw [map_sub, hw, P.obj.d_mul _ hc.1, show P.obj.d c = 0 from hc.2, hb,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add]
      simp [Algebra.smul_def, mul_sub, Algebra.commutes, Int.negOnePow_one]
      abel
    obtain ⟨w, -, hw⟩ := hvP i hi0 hi1 hy
    exact ⟨0, w, by rw [map_zero, zero_add, hw]⟩
  refine ⟨fun y hy => ?_, fun x _ ⟨b, hb⟩ => ⟨0, ?_⟩⟩
  · have hcomp : ∀ i, (decompose P.obj.deg y i : P.obj.carrier) ∈ homogeneousCycles P i :=
      fun i => ⟨(decompose P.obj.deg y i).2, LinearMap.mem_ker.2 (by
        rw [CommDGAlgCat.d_decompose, hy, DirectSum.decompose_zero]; rfl)⟩
    choose x b e using fun i => hj i _ (hcomp i)
    refine ⟨∑ i ∈ (decompose P.obj.deg y).support, x i,
      ∑ i ∈ (decompose P.obj.deg y).support, b i, rfl, ?_⟩
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => e i).trans (DirectSum.sum_support_decompose P.obj.deg y)
  · change TrivSqZeroExt k k at x
    rw [map_zero]
    refine (show x = 0 from ?_).symm
    replace hb := hb.trans (oddClassMap_apply c hc.1 hc.2 x)
    have hf : x.fst = 0 := by
      have h := congrArg (fun z => ((decompose P.obj.deg z 0) : P.obj.carrier)) hb
      simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.decompose_of_mem_same _ (SetLike.algebraMap_mem_graded P.obj.deg x.fst),
        DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ x.snd hc.1) one_ne_zero,
        add_zero] at h
      have h' := hψd (decompose P.obj.deg b (0 + 1) : P.obj.carrier)
      rw [CommDGAlgCat.d_decompose, add_sub_cancel_right, h, AlgHom.commutes] at h'
      exact h'
    rw [hf, map_zero, zero_add] at hb
    have hs : x.snd = 0 := by
      by_contra hne
      refine hc₀ ⟨x.snd⁻¹ • (decompose P.obj.deg b (1 + 1) : P.obj.carrier),
        Submodule.smul_mem _ _ (decompose P.obj.deg b (1 + 1)).2, ?_⟩
      rw [map_smul, CommDGAlgCat.d_decompose, hb, show (1 : ℤ) + 1 - 1 = 1 from rfl,
        DirectSum.decompose_of_mem_same _ (Submodule.smul_mem _ x.snd hc.1), inv_smul_smul₀ hne]
    exact TrivSqZeroExt.ext hf hs

variable {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
  {x : V.left _⦋0⦌} (hx : IsStronglyInitial x)
  (hxB : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
  (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V)

include hx hxB in
/-- **The self-intersection of a point of the affine line is corepresented over `k ⊕ k[1]`.** -/
theorem exists_generator_pointSelfIntersection :
    ∃ c : (algebraFibre (Prestack.pointSelfIntersection hV o).obj
        (squareZeroShift k k k 1)) _⦋0⦌,
      IsStronglyInitial ((pullback.fst _ _ :
        _ ⟶ (Prestack.pointSelfIntersection hV o).obj.left).app _ c) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  let O := Prestack.pointSelfIntersection hV o
  obtain ⟨P, z, hz, hzP, hfP, hvP, c, hc, hc₀, hgen⟩ :=
    exists_isStronglyInitial_selfIntersection_affineLine hT hV hx hxB o
  have hPn : ∀ i < 0, P.1.obj.deg i = ⊥ := fun i hi => (Submodule.eq_bot_iff _).2 fun y hy =>
    eq_zero_of_isSemifree_of_neg P.2 i hi y hy
  have hres : ∀ {C : CommDGAlgCat.{u} k}, (∀ i : ℤ, i < 0 → C.obj.deg i = ⊥) →
      IsHomologyBijective (DerivedGeometry.resolutionProj C) := fun {C} hC =>
    isHomologyBijective_of_surjective _
      (surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha))
      (resolutionProj_exists_primitive C)
  let π₁ := modelledMap (X := resolvedAlgebra P.1) (Y := P) (DerivedGeometry.resolutionProj P.1)
  have hπ₁ : IsIso π₁ :=
    (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
      ((hres hPn).isInvertibleEdge (X := resolvedAlgebra P.1) (Y := P)) (toAnimated k))
  obtain ⟨z₁, hz₁, hz₁P⟩ := exists_isStronglyInitial_of_isIso_class O.2 hz
    (u := (toAnimated k).app _ (CoherentNerve.vertexOf P)) hzP
    (v := resolvedPoint P.1) (@inv _ _ _ _ π₁ hπ₁)
    (ha := @IsIso.inv_isIso _ _ _ _ π₁ hπ₁)
  obtain ⟨p, hp⟩ := exists_fibre_point (W := O.obj) z₁ hz₁P
  let s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ O.obj :=
    InfinityCat.pathFibreProduct.lift (T := Over.mk (𝟙 _)) (𝟙 _) (𝟙 _) rfl
  obtain ⟨a, -⟩ := exists_transports_of_isStronglyInitial (c := p) (hp.symm ▸ hz₁)
    (LanglandsSpectral.sectionValue s (resolvedPoint (CommDGAlgCat.ofAlgebra k k)))
  obtain ⟨g, -⟩ := exists_resolvedClass_eq hT P.2
    (B := CommDGAlgCat.ofAlgebra k k) (fun i hi => (Submodule.eq_bot_iff _).2 fun _ hy =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hy) a
  let j := oddClassMap c hc.1 hc.2
  have hjb : IsHomologyBijective (resolutionMap j) := by
    refine (hres hPn).of_trans ?_
    rw [resolutionMap_proj]
    exact (hres (squareZeroShift_connective k k k zero_le_one)).trans
      (isHomologyBijective_oddClassMap g hfP hvP hc hc₀ hgen)
  have : IsIso (resolvedClass j) :=
    (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
      (hjb.isInvertibleEdge (X := resolvedAlgebra _) (Y := resolvedAlgebra _)) (toAnimated k))
  obtain ⟨z₂, hz₂, hz₂u⟩ :=
    exists_isStronglyInitial_of_isIso_class O.2 hz₁ hz₁P (inv (resolvedClass j))
  obtain ⟨q, hq⟩ := exists_fibre_point (W := O.obj) z₂ hz₂u
  exact ⟨q, hq.symm ▸ hz₂⟩

/-- **Every point over `T ⊕ N[1]` is the transport of a corepresenting one along the map of a
vector.** -/
theorem exists_transports_squareZeroShift_one {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {c : (algebraFibre W (squareZeroShift k k k 1)) _⦋0⦌}
    (hc : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ W.left).app _ c))
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (o : (algebraFibre W (squareZeroShift k T N 1)) _⦋0⦌) :
    ∃ v : k →ₗ[k] N, Transports (resolvedClass (shiftNat (Algebra.ofId k T) v.toAddMonoidHom
      (fun t x => (v.map_smul t x).trans (algebraMap_smul T t (v x)).symm) 1)) c o := by
  obtain ⟨a, ha⟩ := exists_transports_of_isStronglyInitial hc o
  obtain ⟨g, rfl⟩ := exists_resolvedClass_eq (isEquivalence_toAnimated k)
    (isSemifree_squareZeroShift_one k) (squareZeroShift_connective k T N zero_le_one) a
  let e : TrivSqZeroExt T N := g.hom.toAlgHom (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)
  let v : k →ₗ[k] N := LinearMap.toSpanSingleton k N e.snd
  have hv : ∀ (t x : k), v.toAddMonoidHom (t • x) = Algebra.ofId k T t • v.toAddMonoidHom x :=
    fun t x => (v.map_smul t x).trans (algebraMap_smul T t (v x)).symm
  suffices h : shiftNat (Algebra.ofId k T) v.toAddMonoidHom hv 1 = g from ⟨v, by rwa [h]⟩
  refine hom_ext_apply fun (y : TrivSqZeroExt k k) => ?_
  have he : e = TrivSqZeroExt.inr e.snd := TrivSqZeroExt.ext
    ((g.hom.map_mem (n := 1) (x := (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
      ⟨fun _ => rfl, fun h => absurd rfl h⟩).1 one_ne_zero) rfl
  have hy : y = algebraMap k _ y.fst + y.snd • (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) :=
    TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl])
      (by simp [TrivSqZeroExt.algebraMap_eq_inl])
  have hg : g.hom.toAlgHom y = algebraMap k (TrivSqZeroExt T N) y.fst + y.snd • e := by
    exact (congrArg g.hom.toAlgHom hy).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (g.hom.toAlgHom.commutes _) (map_smul _ _ _)))
  refine Eq.trans ?_ hg.symm
  show extensionMap (Algebra.ofId k T) v.toAddMonoidHom hv y = _
  rw [he]
  exact TrivSqZeroExt.ext (by simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl'])
    (by simp [v, TrivSqZeroExt.algebraMap_eq_inl'])

end SatakeTheory.RankOne.LanglandsSpectral

end
