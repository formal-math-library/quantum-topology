import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Orthogonal
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.MainEquivalence.Borel.HighestLine
import Canon.Lemmas.SatakeTheory.Parabolic.Standard
import Canon.Lemmas.SatakeTheory.RankOne.Hopf.BorelTwo

/-!
# Lines fixed by parabolic subgroups

A Borel subgroup fixes a line in the closed cone of a regular highest weight line, so it is
conjugate to the standard one.  A proper parabolic subgroup then misses a negative simple root
vector of some conjugate frame and fixes the line whose weight is positive on that simple coroot
only.

## Main results

* `HopfAlgebra.BorelTorus.exists_adjoint_mem_idealLie`: Borel subgroups are conjugate.
* `HopfAlgebra.IsReductive.exists_isStableUnder_of_isParabolic`: finitely many highest weight lines
  such that every proper parabolic subgroup fixes a translate of one of them.
-/

noncomputable section

open CategoryTheory Module MvPolynomial RootPairing WithConv

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

section Conjugacy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v} [Finite ι] {Y : Type u}
  [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced] {P : BorelTorus k H X}
  (F : RootDecomposition P.torus R)

include F in
/-- **Borel subgroups are conjugate**, on Lie algebras. -/
theorem BorelTorus.exists_adjoint_mem_idealLie {J : Ideal H} [J.IsHopfIdeal k]
    (hJ : Minimal (fun I : Ideal H ↦
      IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J) :
    ∃ g : H →ₐ[k] k, ∀ ξ ∈ P.borelLie, PointDerivation.adjoint g ξ ∈ idealLie k J := by
  have := Fintype.ofFinite ι
  have : Algebra.Smooth k H := smooth_of_charZero
  have := isDomain_of_connectedSpace k H
  obtain ⟨b, hb, -⟩ := F.exists_hasBasedRootDatum
  have hb' := F.borelLie_eq hb
  obtain ⟨T, -, hT⟩ := F.exists_triangularFrame b (fun i ↦ F.rootVec i)
    (fun i l ↦ F.lie_torus l i) fun i ↦ F.rootVec_ne_zero i
  have hT : P.borelLie = (LieSubalgebra.lieSpan k (PointDerivation k H)
      (Set.range (torusLie P.torus) ∪ Set.range T.e)).toSubmodule := by rw [hT, hb']; rfl
  obtain ⟨V, hV, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) (l := b.twoRho)
    fun i hi ↦ (b.coroot'_twoRho hi).symm ▸ zero_le_two
  have hL := (isStableLine_iff hT).2 ⟨_, v, hv, hv0, rfl⟩
  obtain ⟨x, hx, hxv, -, hxJ⟩ :=
    FDComod.exists_isStableLine V (finBasis k V) hJ.prop.1 hJ.prop.2 hv0
  obtain ⟨t, g, rfl⟩ := FDComod.exists_eq_smul_act_of_existsUnique V (finBasis k V)
    P.isBorel.prop.1 P.isBorel.prop.2 (existsUnique_isStableLine hT V) hL hx hxv
  have ht : t ≠ 0 := left_ne_zero_of_smul hx
  let f : PointDerivation k H →ₗ⁅k⁆ PointDerivation k H :=
    { PointDerivation.adjoint g with map_lie' := PointDerivation.adjoint_bracket g _ _ }
  have hstab (ξ) (hξ : ξ ∈ P.borelLie) : V.lieAction ξ v ∈ Submodule.span k {v} :=
    FDComod.coact_mem_range_mkQ_iff.1 (hL.2 v (Submodule.mem_span_singleton_self v)) _
      (P.mem_borelLie.1 hξ)
  have := F.isSolvable_borelSubalgebra b
  refine ⟨g, fun ξ hξ ↦ le_idealLie_of_isSolvable hJ
    (L := (f.comp (F.borelSubalgebra b).incl).range) (fun η hη ↦ ?_) ⟨⟨ξ, (hb'.le hξ :)⟩, rfl⟩⟩
  obtain ⟨ζ, rfl⟩ := PointDerivation.adjoint_surjective g η
  have h1 : V.lieAction (PointDerivation.adjoint g ζ) (t • FDComod.act g.toLinearMap V v) ∈
      Submodule.span k {t • FDComod.act g.toLinearMap V v} :=
    FDComod.coact_mem_range_mkQ_iff.1 (hxJ _ (Submodule.mem_span_singleton_self _)) _
      ((mem_idealLie J).1 hη)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrArg (fun x ↦ t⁻¹ • FDComod.act (pointInv g).toLinearMap V x) hc
  simp only [map_smul, V.lieAction_adjoint_act, V.act_pointInv_act, smul_comm c,
    inv_smul_smul₀ ht] at h2
  exact ⟨⟨ζ, hb'.le (P.mem_borelLie_of_lieAction_mem F hb' hv0 hv.mem (fun i hi ↦
    (b.coroot'_twoRho hi).symm ▸ two_pos) hstab (Submodule.mem_span_singleton.2 ⟨c, h2⟩))⟩, rfl⟩

end Conjugacy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

omit [IsAlgClosed k] [CharZero k] in
/-- The points of a closed subgroup keep its Lie algebra. -/
theorem adjoint_mem_idealLie {J : Ideal H} [J.IsHopfIdeal k] {g : H →ₐ[k] k} (hg : ∀ a ∈ J, g a = 0)
    {ξ : PointDerivation k H} (hξ : ξ ∈ idealLie k J) :
    PointDerivation.adjoint g ξ ∈ idealLie k J := by
  refine (mem_idealLie J).2 fun a ha ↦ ?_
  have h := congrArg (fun φ ↦ φ.ofConv a) (PointDerivation.toConv_toForm_adjoint g ξ)
  refine h.trans (convMul_apply_eq_zero_of_mem (fun b hb ↦ convMul_apply_eq_zero_of_mem hg
    ((mem_idealLie J).1 hξ) hb) (fun b hb ↦ hg _ ?_) ha)
  exact (inferInstance : J.IsHopfIdeal k).antipode_mem hb

variable [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {V : FDComod k H} {v : V}

/-- A closed subgroup that contains a conjugate of a Borel subgroup keeps a translate of the highest
weight line if its Lie algebra does. -/
theorem BorelTorus.isStableUnder_act (hV : ∃! L : Submodule k V, FDComod.IsStableLine P.borel L)
    (hv : FDComod.IsStableLine P.borel (Submodule.span k {v})) {I : Ideal H} [I.IsHopfIdeal k]
    {g : H →ₐ[k] k} (hg : ∀ ξ ∈ P.borelLie, PointDerivation.adjoint g ξ ∈ idealLie k I)
    (hI : ∀ ξ, PointDerivation.adjoint g ξ ∈ idealLie k I →
      V.lieAction ξ v ∈ Submodule.span k {v}) :
    FDComod.IsStableUnder I (Submodule.span k {FDComod.act g.toLinearMap V v}) := by
  have := P.isBorel.prop.1.1
  have := P.isBorel.prop.1.2.2
  refine fun w hw ↦ FDComod.coact_mem_range_mkQ_iff.2 fun φ hφ ↦
    FDComod.act_mem_of_forall_point_of_ideal (fun h hh w hw ↦ ?_) hφ hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [map_smul]
  refine Submodule.smul_mem _ c ?_
  set u := FDComod.act g.toLinearMap V v
  set w := FDComod.act (pointInv g).toLinearMap V (FDComod.act h.toLinearMap V u) with hw'
  have hgw : FDComod.act g.toLinearMap V w = FDComod.act h.toLinearMap V u := by
    refine (V.act_mul_point (toConv g) (toConv (pointInv g)) _).symm.trans ?_
    rw [toConv_pointInv, mul_inv_cancel]
    exact LinearMap.congr_fun (FDComod.act_counit V) _
  have hinj (g : H →ₐ[k] k) (x : V) (hx : FDComod.act g.toLinearMap V x = 0) : x = 0 := by
    rw [← V.act_pointInv_act g x, hx, map_zero]
  have hv0 : v ≠ 0 := by
    rintro rfl
    have := hv.1
    rw [Submodule.span_zero_singleton, finrank_bot] at this
    exact zero_ne_one this
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 (hinj _ _ (hinj _ _ (hinj _ _ h0)))
  have hmap (g : H →ₐ[k] k) {x y : V} (hxy : x ∈ Submodule.span k {y}) :
      FDComod.act g.toLinearMap V x ∈ Submodule.span k {FDComod.act g.toLinearMap V y} := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxy
    exact Submodule.mem_span_singleton.2 ⟨c, (map_smul _ c y).symm⟩
  have hline : FDComod.IsStableLine P.borel (Submodule.span k {w}) := by
    refine ⟨finrank_span_singleton hw0, fun x hx ↦ FDComod.coact_mem_range_mkQ_iff.2 fun φ hφ ↦
      FDComod.act_mem_of_forall_lieAction_of_ideal (fun ξ hξ x hx ↦ ?_) hφ hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨η, hη⟩ := PointDerivation.adjoint_surjective h (PointDerivation.adjoint g ξ)
    obtain ⟨ζ, rfl⟩ := PointDerivation.adjoint_surjective g η
    have hζ : PointDerivation.adjoint g ζ ∈ idealLie k I := by
      rw [← PointDerivation.adjoint_pointInv_adjoint h (PointDerivation.adjoint g ζ), hη]
      have hi (a : H) (ha : a ∈ I) : pointInv h a = 0 :=
        hh (antipode k a) ((inferInstance : I.IsHopfIdeal k).antipode_mem ha)
      exact adjoint_mem_idealLie hi (hg ξ (P.mem_borelLie.2 hξ))
    have h1 := hmap (pointInv g) (hmap h (hmap g (hI ζ hζ)))
    rwa [← V.lieAction_adjoint_act, ← V.lieAction_adjoint_act, hη, ← hgw, V.lieAction_adjoint_act,
      V.act_pointInv_act, V.act_pointInv_act] at h1
  have h1 := hmap g (hV.unique hline hv ▸ Submodule.mem_span_singleton_self w :
    w ∈ Submodule.span k {v})
  rwa [hgw] at h1

omit [IsAlgClosed k] [Module.Finite ℤ X] [Algebra.FiniteType k H] in
/-- The line of a singular vector of non-zero weight on a simple coroot is not stable. -/
theorem TriangularFrame.not_isStableUnder_bot {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*}
    [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} (T : TriangularFrame φ b) {μ : X}
    (hv0 : v ≠ 0) (hv : (T.weightRep V).IsSingular μ v) {i : b.support} (hi : R.coroot' i μ ≠ 0) :
    ¬ FDComod.IsStableUnder (⊥ : Ideal H) (Submodule.span k {v}) := fun h ↦ by
  have h0 : (T.weightRep V).f i v ∈ Submodule.span k {v} :=
    FDComod.coact_mem_range_mkQ_iff (J := (⊥ : Ideal H)).1
      (h v (Submodule.mem_span_singleton_self v)) (PointDerivation.toForm k H (T.f i))
        fun a ha ↦ by rw [(Submodule.mem_bot H).1 ha, map_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := (T.weightRep V).e_f_apply i hv.mem
  rw [hv.e_eq_zero, map_zero, zero_add, ← hc, map_smul, hv.e_eq_zero, smul_zero, eq_comm,
    smul_eq_zero, Int.cast_eq_zero] at h1
  exact h1.elim hi hv0

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Proper parabolic subgroups fix highest weight lines.**  Finitely many irreducible
representations have highest weight lines with closed cones such that every proper parabolic
subgroup keeps a translate of one of them. -/
theorem IsReductive.exists_isStableUnder_of_isParabolic (hH : IsReductive k H) :
    ∃ (S : Type u) (_ : Finite S) (V : S → FDComod k H) (v : ∀ s, V s),
      (∀ s (n : ℕ) (b : Basis (Fin n) k (V s)) (u : V s), u ≠ 0 →
        IsConeSpecialization k (fun i ↦ FDComod.coeffMap (V s) (b.coord i) (v s)) (b.repr u) →
          ∃ (t : k) (g : H →ₐ[k] k), u = t • FDComod.act g.toLinearMap (V s) (v s)) ∧
      (∀ s, ∃ J : Ideal H, Minimal (fun I : Ideal H ↦
        IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J ∧
          FDComod.IsStableLine J (Submodule.span k {v s})) ∧
      (∀ s, ¬ FDComod.IsStableUnder (⊥ : Ideal H) (Submodule.span k {v s})) ∧
      ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H'), IsParabolic π →
        ¬ Function.Injective π → ∃ s, ∃ g : H →ₐ[k] k,
          FDComod.IsStableUnder (RingHom.ker (π : H →ₐ[k] H'))
            (Submodule.span k {FDComod.act g.toLinearMap (V s) (v s)}) := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have := isDomain_of_connectedSpace k H
  obtain ⟨X, _, _, _, ⟨P₀⟩⟩ := hH.exists_pinning
  let P := P₀.toBorelTorus
  obtain ⟨ι, _, R, hR, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, hb, -⟩ := F.exists_hasBasedRootDatum
  have hb' := F.borelLie_eq hb
  obtain ⟨T, -, hT⟩ := F.exists_triangularFrame b (fun i ↦ F.rootVec i)
    (fun i l ↦ F.lie_torus l i) fun i ↦ F.rootVec_ne_zero i
  have hT : P.borelLie = (LieSubalgebra.lieSpan k (PointDerivation k H)
      (Set.range (torusLie P.torus) ∪ Set.range T.e)).toSubmodule := by rw [hT, hb']; rfl
  have hμ (s : b.support) : ∃ μ : X, ∀ i ∈ b.support, 0 ≤ R.coroot' i μ ∧
      (R.coroot' i μ = 0 ↔ i ≠ s) := by
    obtain ⟨l, hl⟩ := SatakeTheory.Parabolic.exists_face (R := R.flip) b.flip {i | i ≠ s}
    refine ⟨(evalEquiv ℤ X).symm l.toIntLinearMap, fun i hi ↦ ?_⟩
    have : R.coroot' i ((evalEquiv ℤ X).symm l.toIntLinearMap) = l (R.coroot i) :=
      (hR _ _).trans (apply_evalEquiv_symm_apply _ _ _ _)
    rw [this]
    exact hl i hi
  choose μ hμ using hμ
  choose V hV v hv hv0 using fun s ↦ TriangularFrame.exists_simple_of_dominant (F := T) (l := μ s)
    fun i hi ↦ (hμ s i hi).1
  have hL (s) := (BorelTorus.isStableLine_iff hT).2 ⟨_, v s, hv s, hv0 s, rfl⟩
  have hV' (s) := BorelTorus.existsUnique_isStableLine hT (V s)
  refine ⟨b.support, inferInstance, V, v, fun s n b u hu huv ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    fun H' _ _ π hπ hinj ↦ ?_⟩
  · exact FDComod.exists_eq_smul_act_of_existsUnique (V s) b P.isBorel.prop.1 P.isBorel.prop.2
      (hV' s) (hL s) hu huv
  · exact ⟨P.borel, P.isBorel, hL s⟩
  · exact T.not_isStableUnder_bot (hv0 s) (hv s) fun h ↦ (hμ s s s.2).2.1 h rfl
  · obtain ⟨hsurj, J, hJ, hJπ⟩ := hπ
    have := hJ.prop.1.1
    have : (RingHom.ker (π : H →ₐ[k] H')).IsHopfIdeal k :=
      SatakeTheory.RankOne.BorelTwo.isHopfIdeal_ker k (π : H →ₐ[k] H') (Bialgebra.comulAlgHom k H')
        (AlgHom.ext fun a ↦ CoalgHomClass.map_comp_comul_apply π a) (Bialgebra.counitAlgHom k H')
        (AlgHom.ext fun a ↦ CoalgHomClass.counit_comp_apply π a) (antipodeAlgHom k H')
        (AlgHom.ext fun a ↦ Hopf.bialgHom_antipode π a)
    obtain ⟨g, hg⟩ := P.exists_adjoint_mem_idealLie F hJ
    have hg' (ξ) (hξ : ξ ∈ P.borelLie) : PointDerivation.adjoint g ξ ∈
        idealLie k (RingHom.ker (π : H →ₐ[k] H')) :=
      (mem_idealLie _).2 fun a ha ↦ (mem_idealLie _).1 (hg ξ hξ) a (hJπ ha)
    let f : PointDerivation k H →ₗ⁅k⁆ PointDerivation k H :=
      { PointDerivation.adjoint g with map_lie' := PointDerivation.adjoint_bracket g _ _ }
    let q := (idealLie k (RingHom.ker (π : H →ₐ[k] H'))).comap f
    obtain ⟨s, hs⟩ : ∃ s, T.f s ∉ q := by
      by_contra! hall
      have htop : q = ⊤ := eq_top_iff.2 (T.lieSpan_eq_top ▸ LieSubalgebra.lieSpan_le.2 (by
        rintro _ ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact hg' _ (hT ▸ LieSubalgebra.subset_lieSpan (.inl ⟨l, rfl⟩))
        · exact hg' _ (hT ▸ LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩))
        · exact hall i))
      refine hinj ((injective_iff_map_eq_zero π).2 fun a ha ↦ ?_)
      have h1 := le_generatedIdeal_idealLie (k := k) (RingHom.ker (π : H →ₐ[k] H')) ha
      have h2 : (idealLie k (RingHom.ker (π : H →ₐ[k] H'))).toSubmodule = ⊤ :=
        eq_top_iff.2 fun ξ _ ↦ by
          obtain ⟨ζ, rfl⟩ := PointDerivation.adjoint_surjective g ξ
          exact (htop ▸ LieSubalgebra.mem_top ζ : ζ ∈ q)
      rwa [h2, generatedIdeal_top] at h1
    refine ⟨s, g, P.isStableUnder_act (hV' s) (hL s) hg' fun ξ hξ ↦
      P.lieAction_mem_of_borelLie_le F hb' hT (hV' s) (hv0 s) (hv s) ?_ (q := q) ?_ ?_ hξ⟩
    · exact fun ξ hξ ↦ FDComod.coact_mem_range_mkQ_iff.1
        ((hL s).2 _ (Submodule.mem_span_singleton_self _)) _ (P.mem_borelLie.1 hξ)
    · exact hg'
    · intro i hi
      have hi0 : R.coroot' i (μ s) = 0 := (hμ s i i.2).2.2 fun h ↦ hs (Subtype.ext h ▸ hi)
      obtain ⟨p, hp⟩ := (T.weightRep (V s)).opposite.exists_e_pow_eq_zero i (v s)
      obtain ⟨m, hm, h⟩ := (T.weightRep (V s)).exists_nat_of_singular i (hv s).mem (hv0 s)
        ((hv s).e_eq_zero _) hp
      rw [hi0, eq_comm, Nat.cast_eq_zero] at hm
      rwa [hm, zero_add, pow_one] at h

end HopfAlgebra
