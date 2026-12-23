import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Push.BorelContraction

/-!
# The Borel subgroup of a parabolic subgroup

Let `B` be a Borel subgroup of a connected reductive group and `P` the standard parabolic subgroup
of a dominant cocharacter. Then `B` is the inverse image of the Borel subgroup `B ∩ M` of the Levi
subgroup `M` under the projection of `P` onto `M`.

## Main definitions and results

* `MainEquivalence.leviBorelInclusion`, `MainEquivalence.leviBorelProjection`: the maps between `B`
  and `B ∩ M`.
* `MainEquivalence.isPullback_leviBorelProjection`: `B` is the inverse image of `B ∩ M`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands PositiveGradedBialgebra RootPairing SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) {l : Λ →+ ℤ} {R : Type u}
  [CommRing R] [Algebra k R]

/-- The limit of a point of the Borel subgroup is its projection to the Levi subgroup. -/
theorem pointHom_leviHom (hA : attractorIdeal (innerAction P.torus) l ≤ P.borel)
    (h₀ : attractorIdeal (innerAction P.torusRestriction) l = ⊥) (g : Points k (H ⧸ P.borel) R)
    (x : H) : pointHom g (inclusionHom (k := k) hA (leviHom (innerAction P.torus) l
      (Ideal.Quotient.mk _ x))) =
        pointHom (contractPoint h₀ 0 g) (Ideal.Quotient.mk P.borel x) := by
  let q : H ⧸ fixedIdeal (innerAction P.torus) l →ₐ[k] H ⧸ P.borel :=
    ((inclusionHom hA).comp (leviHom (innerAction P.torus) l) : _ →ₐc[k] H ⧸ P.borel)
  refine LinearMap.congr_fun (linearMap_ext_grading (innerAction P.torus)
    (f := ((pointHom g).comp (q.comp (Ideal.Quotient.mkₐ k _))).toLinearMap)
    (g := ((pointHom (contractPoint h₀ 0 g)).comp (Ideal.Quotient.mkₐ k P.borel)).toLinearMap)
    fun y a ha => ?_) x
  have ha' : Ideal.Quotient.mk P.borel a ∈ (innerAction P.torusRestriction).grading y :=
    map_mem_grading (φ := P.torus) (φ' := P.torusRestriction) (s := .id Λ)
      (c := Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
      (by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl) ha
  refine Eq.trans ?_ (pointHom_contractPoint h₀ 0 g ha').symm
  by_cases hy : l y = 0
  · rw [hy, Int.toNat_zero, pow_zero, one_mul]
    exact congrArg (fun b => pointHom g (inclusionHom (k := k) hA b)) (leviHom_of_mem _ l ha hy)
  · have h₀ : a ∈ fixedIdeal (innerAction P.torus) l := Ideal.subset_span ⟨y, hy, ha⟩
    have h : leviHom (innerAction P.torus) l (Ideal.Quotient.mk _ a) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h₀, map_zero]
    refine (congrArg (fun b => pointHom g (inclusionHom (k := k) hA b)) h).trans ?_
    rcases lt_or_gt_of_ne hy with hy | hy
    · have h₁ : a ∈ attractorIdeal (innerAction P.torus) l := Ideal.subset_span ⟨y, hy, ha⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hA h₁)]
      simp
    · rw [zero_pow (by omega)]
      simp

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H)

/-- The inclusion of the Borel subgroup of the Levi subgroup, on functions. -/
def leviBorelInclusion (l : Λ →+ ℤ) : H ⧸ P.borel →ₐc[k]
    (H ⧸ fixedIdeal (innerAction P.torus) l) ⧸ (leviBorelTorus hH P l).borel :=
  quotientHom ((Bialgebra.Quotient.mkBialgHom (R := k) (leviBorelTorus hH P l).borel).comp
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l))) fun _ hx =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)

/-- The cocharacter is central in the Levi subgroup. -/
theorem fixedIdeal_leviBorelTorus :
    fixedIdeal (innerAction (leviBorelTorus hH P l).torusRestriction) l = ⊥ := by
  refine Ideal.span_eq_bot.2 fun b ⟨x, hx, hb⟩ => ?_
  obtain ⟨a, ha, rfl⟩ := exists_mem_grading_of_surjective (φ := P.torus)
    (c := (Bialgebra.Quotient.mkBialgHom (R := k) (leviBorelTorus hH P l).borel).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l)))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) rfl hb
  have h : a ∈ fixedIdeal (innerAction P.torus) l := Ideal.subset_span ⟨x, hx, ha⟩
  exact (congrArg (Ideal.Quotient.mk _) (Ideal.Quotient.eq_zero_iff_mem.2 h)).trans (map_zero _)

/-- A point of the Borel subgroup of the Levi subgroup is the product of its image in the torus and
a point of the unipotent radical. -/
theorem exists_subgroupPoints_levi
    {r : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P l).borel}
    (hr : ∀ f, (leviBorelTorus hH P l).productHom (r f) = f ⊗ₜ[k] 1)
    (v : Points k (_ ⧸ (leviBorelTorus hH P l).borel) R) : ∃ n : Points k (H ⧸ P.radical) R,
      subgroupPoints (fixedIdeal (innerAction P.torus) l)
        (subgroupPoints (leviBorelTorus hH P l).borel v) =
        torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
          (((pointHom v).comp (r : AddMonoidAlgebra k Λ →ₐ[k] _ ⧸ (leviBorelTorus hH P l).borel) :
            AddMonoidAlgebra k Λ →* R).comp (AddMonoidAlgebra.of k Λ)) *
              subgroupPoints P.radical n := by
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨n, hn⟩ := (leviBorelTorus hH P l).exists_subgroupPoints_mul_eq
    ((leviBorelTorus hH P l).productHom_injective
      ((leviBorelTorus hH P l).injective_torus_radical (isReductive_levi hH P l)))
    (r := (r : AddMonoidAlgebra k Λ →ₐ[k] _)) hr v
  obtain ⟨n', hn'⟩ := exists_subgroupPoints_eq P.radical (g := subgroupPoints _
    (subgroupPoints (leviBorelTorus hH P l).radical n)) fun x hx =>
      subgroupPoints_vanish _ n (Ideal.mem_map_of_mem _ hx)
  refine ⟨n', ?_⟩
  rw [hn, map_mul, hn']
  rfl

variable (hl : P.IsDominant l)

section Limits

include hH hl

/-- The points with limit `1` under a dominant cocharacter lie in the unipotent radical. -/
theorem radical_le_unipotentIdeal : P.radical ≤ unipotentIdeal (innerAction P.torus) l := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hrad : P.radical = F.radicalIdeal b :=
    P.isUnipotentRadical.unique (by rw [hb]; exact F.isUnipotentRadical b)
  have hl' : ∀ i, b.IsPos i → 0 ≤ l (R.root i) := (attractorIdeal_le_borelIdeal_iff F l b).1
    (hb ▸ (attractorIdeal_le_borel_iff hH P l).2 hl)
  rw [hrad, eq_generatedIdeal_idealLie (k := k) (unipotentIdeal (innerAction P.torus) l),
    toSubmodule_idealLie_unipotent F]
  refine generatedIdeal_anti (Submodule.span_mono (Set.image_mono fun i hi => ?_))
  by_contra h
  rw [Set.mem_ofPred_eq] at h hi
  have h' := hl' (R.reflectionPerm i i) <| by
    have h0 := b.height_ne_zero i
    have h1 : b.height (R.reflectionPerm i i) = -b.height i := b.height_reflectionPerm_self i
    rw [Base.isPos_iff] at h ⊢
    omega
  rw [root_reflectionPerm, reflection_apply_self, map_neg] at h'
  omega

/-- A point of the parabolic subgroup is the product of its limit and a point of the unipotent
radical of the Borel subgroup. -/
theorem exists_subgroupPoints_eq_mul
    (g : Points k (H ⧸ attractorIdeal (innerAction P.torus) l) R) :
    ∃ w : Points k (H ⧸ P.radical) R, subgroupPoints _ g =
      subgroupPoints _ (contract (innerAction P.torus) l 0 g) * subgroupPoints P.radical w := by
  let T := innerAction P.torus
  obtain ⟨w, hw⟩ := exists_subgroupPoints_eq P.radical
    (g := subgroupPoints _ ((contract T l 0 g)⁻¹ * g)) fun _ hx =>
      (forall_unipotentIdeal_iff T l _).2 (by
        change contractEnd T l 0 ((contract T l 0 g)⁻¹ * g) = 1
        rw [map_mul, map_inv]
        change (contract T l 0 (contract T l 0 g))⁻¹ * contract T l 0 g = 1
        rw [contract_contract, mul_zero, inv_mul_cancel]) _ (radical_le_unipotentIdeal P hH hl hx)
  exact ⟨w, by rw [hw, ← map_mul, mul_inv_cancel_left]⟩

/-- A point of the parabolic subgroup is in the Borel subgroup if its projection to the Levi
subgroup is. -/
theorem pointHom_eq_zero_of_levi {g : Points k (H ⧸ attractorIdeal (innerAction P.torus) l) R}
    (hg : ∀ x ∈ P.borel, pointHom g (leviHom (innerAction P.torus) l (Ideal.Quotient.mk _ x)) = 0)
    {x : H} (hx : x ∈ P.borel) : pointHom g (Ideal.Quotient.mk _ x) = 0 := by
  let T := innerAction P.torus
  obtain ⟨m, hm⟩ := exists_subgroupPoints_eq P.borel (g := subgroupPoints _ (contract T l 0 g))
    fun x hx => (pointHom_leviAlgHom T l g x).symm.trans (hg x hx)
  obtain ⟨w, hw⟩ := exists_subgroupPoints_eq_mul P hH hl g
  obtain ⟨u, hu⟩ := exists_subgroupPoints_eq P.borel (g := subgroupPoints P.radical w) fun _ hx =>
    subgroupPoints_vanish _ w (P.isUnipotentRadical.1.1 hx)
  rw [← hm, ← hu, ← map_mul] at hw
  exact (congrArg (pointHom · x) hw).trans (subgroupPoints_vanish P.borel _ hx)

end Limits

/-- The projection of the Borel subgroup onto that of the Levi subgroup, on functions. -/
def leviBorelProjection : (H ⧸ fixedIdeal (innerAction P.torus) l) ⧸
    (leviBorelTorus hH P l).borel →ₐc[k] H ⧸ P.borel :=
  quotientHom ((inclusionHom ((attractorIdeal_le_borel_iff hH P l).2 hl)).comp
    (leviHom (innerAction P.torus) l)) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      refine (pointHom_leviHom P ((attractorIdeal_le_borel_iff hH P l).2 hl)
        (attractorIdeal_torusRestriction hH P hl) (universalPoint k (H ⧸ P.borel)) x).trans ?_
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

/-- The projection is the identity on the Borel subgroup of the Levi subgroup. -/
theorem leviBorelInclusion_leviBorelProjection (b) :
    leviBorelInclusion P hH l (leviBorelProjection P hH hl b) = b := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine Eq.trans ?_ (congrArg _ (inclusionHom_leviHom (innerAction P.torus) l b))
  change leviBorelInclusion P hH l (inclusionHom ((attractorIdeal_le_borel_iff hH P l).2 hl)
    (leviHom _ l b)) = _
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (leviHom (innerAction P.torus) l b)
  rw [← ha]
  rfl

/-- The projection respects the maps to the torus. -/
theorem leviBorelProjection_apply {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P l).borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    (hr' : ∀ f, (leviBorelTorus hH P l).productHom (r' f) = f ⊗ₜ[k] 1) (f : AddMonoidAlgebra k Λ) :
    leviBorelProjection P hH hl (r' f) = r f := by
  let hA := (attractorIdeal_le_borel_iff hH P l).2 hl
  let T := innerAction P.torus
  let u := universalPoint k (H ⧸ P.borel)
  let g := Points.comap (inclusionHom (k := k) hA) u
  let v := Points.comap (leviBorelProjection P hH hl) u
  obtain ⟨n, hn⟩ := exists_subgroupPoints_levi P hH hr' v
  obtain ⟨w, hw⟩ := exists_subgroupPoints_eq_mul P hH hl g
  have hm : subgroupPoints _ (contract T l 0 g) = subgroupPoints (fixedIdeal T l)
      (subgroupPoints (leviBorelTorus hH P l).borel v) :=
    Points.toAlgHom_injective (AlgHom.ext fun x => (pointHom_leviAlgHom T l g x).symm)
  rw [hm, hn, mul_assoc, ← map_mul] at hw
  refine Eq.trans ?_ (P.pointHom_eq_lift (r := (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) hr
    (b := u) hw f).symm
  exact (DFunLike.congr_fun ((AddMonoidAlgebra.lift k _ Λ).apply_symm_apply
    (((leviBorelProjection P hH hl).comp r' : _ →ₐc[k] H ⧸ P.borel) :
      AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) f).symm

/-- **The Borel subgroup is the inverse image** of that of the Levi subgroup. -/
theorem isPullback_leviBorelProjection :
    IsPullback (groupMap (inclusionHom (k := k) ((attractorIdeal_le_borel_iff hH P l).2 hl)))
      (groupMap (leviBorelProjection P hH hl)) (parabolicToLevi (innerAction P.torus) l)
      (leviBorelTorus hH P l).borelInclusion := by
  refine IsPullback.of_map (Over.forget _) ?_ (isPullback_SpecMap_of_isPushout _ _ _ _ ?_)
  · let M := H ⧸ fixedIdeal (innerAction P.torus) l
    let q : M ⧸ (leviBorelTorus hH P l).borel →ₐ[k] H ⧸ P.borel := leviBorelProjection P hH hl
    have h : (leviBorelTorus hH P l).borelInclusion = algHomEquivSpec (A := M)
      (Ideal.Quotient.mkₐ k (leviBorelTorus hH P l).borel) := rfl
    rw [h]
    exact (algHomEquivSpec_comp _ _).symm.trans (algHomEquivSpec_comp q
      (Ideal.Quotient.mkₐ k (leviBorelTorus hH P l).borel))
  refine ⟨⟨by rfl⟩, ⟨Limits.PushoutCocone.isColimitAux' _ fun s => ?_⟩⟩
  have h₀ : ∀ x ∈ P.borel, s.inl.hom.comp (Ideal.Quotient.mk _) x = 0 := fun x hx => by
    let _ : Algebra k s.pt := (s.inl.hom.comp (algebraMap k _)).toAlgebra
    let f : H ⧸ attractorIdeal (innerAction P.torus) l →ₐ[k] s.pt :=
      { s.inl.hom with commutes' := fun _ => rfl }
    refine pointHom_eq_zero_of_levi P hH hl (g := Points.ofAlgHom k _ f) (fun x hx => ?_) hx
    exact (ConcreteCategory.congr_hom s.condition (Ideal.Quotient.mk _ x)).trans
      ((congrArg s.inr.hom (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx))).trans
        (map_zero _))
  refine ⟨CommRingCat.ofHom (Ideal.Quotient.lift P.borel _ h₀),
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl)),
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun y => ?_)), fun hm _ =>
      CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x =>
        ConcreteCategory.congr_hom hm (Ideal.Quotient.mk _ x)))⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (leviHom (innerAction P.torus) l y)
  have h : leviBorelProjection P hH hl (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk P.borel a :=
    (congrArg (inclusionHom (k := k) ((attractorIdeal_le_borel_iff hH P l).2 hl)) ha.symm :)
  exact (congrArg (Ideal.Quotient.lift P.borel _ h₀) h).trans ((congrArg s.inl.hom ha).trans
    (ConcreteCategory.congr_hom s.condition y))

end MainEquivalence
