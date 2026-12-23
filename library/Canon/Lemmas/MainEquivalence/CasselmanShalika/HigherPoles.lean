import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitCharacter
import Canon.Lemmas.MainEquivalence.Irregular.WhittakerPoints
import Canon.MainEquivalence.OrbitResidue

/-!
# Loops in `N` with higher poles

The loops in `N` with poles of order at most `M β` along the positive roots `β` are, up to arcs, the
values of a universal point `orbitLoop`.  If `m ≤ M`, this point is in other coordinates a product:
the second factor is the universal point for `m`, and the first one has only the terms `t ^ n` with
`n < -m β`.  If `m` is the height, then the first factor has no residues along the simple roots, so
the sum of the residues is that of the second factor.

## Main results

* `HopfAlgebra.CellDatum.map_orbitLoop_of_additive`: the values of additive functions at the
  universal point.
* `SatakeTheory.MainEquivalence.exists_orbitLoop_equiv`: other coordinates on an orbit.
* `SatakeTheory.MainEquivalence.exists_orbitLoop_mul`: the product.
* `SatakeTheory.MainEquivalence.exists_orbitLoop_of_mem`: loops in `N` keep the orbits.
* `SatakeTheory.MainEquivalence.exists_orbitLoop_smul`: the product for multiples of the height.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra MvPolynomial SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  {m : ι → ℤ} {ν : Y} {S : Type u} [CommRing S] [Algebra k S]

variable {D} in
/-- More affine roots give more products. -/
theorem monomials_mono {A B : Set (ι × ℤ)} (h : A ⊆ B) : D.monomials A ≤ D.monomials B :=
  iSup₂_le fun _ hp => monomialRoot_le_monomials (h hp)

/-- The universal point of an orbit is trivial at the origin. -/
theorem map_orbitLoop_eq_one {R : Type u} [CommRing R] [Algebra k R]
    {f : MvPolynomial (D.OrbitIndex b m ν) S →ₐ[k] R} (h : ∀ a, f (MvPolynomial.X a) = 0) :
    pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν S) = 1 := by
  have key (s : ℕ → Prop) [DecidablePred s] : mapCoeffAlgHom f ∘ D.orbitParameter b m ν S s = 0 :=
    funext fun i => by simp [mapCoeff_orbitParameter, h]
  rw [map_orbitLoop, key, key, rootProduct_zero, one_mul]

/-- If the lowest terms are those of the residues, the two characters agree. -/
theorem residueCharacter_height (ν : Y) (S : Type u) [CommRing S] :
    D.residueCharacter b b.height ν S = D.orbitCharacter b b.height ν S := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := b.height_one_of_mem_support i.2
  rw [orbitParameter, orbitParameter, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos trivial]
  split_ifs with hj
  · exact congrArg _ (by rw [hi])
  · rw [HahnSeries.coeff_zero, HahnSeries.coeff_single_of_ne]
    change (-1 : ℤ) ≠ j - b.height i
    omega

variable (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {U : Subgroup (LoopGroup k H k)}
  {ψ : LoopGroup k H k → k}
  (hadd : ∀ g ∈ U, ∀ g' ∈ U, ψ (g * g') = ψ g + ψ g') {n : ℤ}
  (hx : ∀ i r, ψ (D.x i r) = open Classical in if i ∈ b.support then r.coeff n else 0)

include hpos hadd hx

/-- The values of an additive function at a product of root points. -/
theorem map_rootProduct_of_additive {r : {i // b.IsPos i} → LaurentSeries k}
    (hr : ∀ i, D.x i.1 (r i) ∈ U) : ψ (D.rootProduct b r) =
      ∑ i : b.support, (r ⟨i, b.isPos_of_mem_support i.2⟩).coeff n := by
  classical
  let F (i : ι) : LoopGroup k H k := if hi : b.IsPos i then D.x i (r ⟨i, hi⟩) else 1
  have hF (i : ι) : F i ∈ U := by
    unfold F
    split_ifs with hi
    · exact hr ⟨i, hi⟩
    · exact one_mem _
  have hL (L : List ι) : ψ (L.map F).prod = (L.map fun i => ψ (F i)).sum := by
    induction L with
    | nil => simpa using hadd 1 (one_mem _) 1 (one_mem _)
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, hadd _ (hF i) _ (Subgroup.list_prod_mem _ fun g hg => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg; exact hF j), ih, List.map_cons, List.sum_cons]
  refine (hL _).trans ((List.sum_toFinset _ D.lpos_nodup).symm.trans ?_)
  rw [← Finset.sum_subset (s₁ := b.support) (fun i hi => List.mem_toFinset.2
    ((hpos i).2 (b.isPos_of_mem_support hi))) fun i hi hi' => ?_, ← Finset.sum_coe_sort]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [show F i = _ from dif_pos (b.isPos_of_mem_support i.2), hx, if_pos i.2]
  · rw [show F i = _ from dif_pos ((hpos i).1 (List.mem_toFinset.1 hi)), hx, if_neg hi']

/-- The values of an additive function at the universal point of an orbit. -/
theorem map_orbitLoop_of_additive (hU : D.monomials (D.orbitRoots b m ν) ≤ U)
    (f : MvPolynomial (D.OrbitIndex b m ν) S →ₐ[k] k) :
    ψ (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν S)) = f (∑ i : b.support,
      (D.orbitParameter b m ν S (fun _ => True) ⟨i, b.isPos_of_mem_support i.2⟩).coeff n) := by
  have hr (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
      D.x i.1 ((mapCoeffAlgHom f ∘ D.orbitParameter b m ν S s) i) ∈ U :=
    hU (D.x_orbitParameter_mem_monomials b f s i)
  rw [map_orbitLoop, hadd _ (D.rootProduct_mem b (hr _)) _ (D.rootProduct_mem b (hr _)),
    D.map_rootProduct_of_additive b hpos hadd hx (hr _),
    D.map_rootProduct_of_additive b hpos hadd hx (hr _), ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Function.comp_apply, LaurentSeries.coeff_mapCoeffAlgHom,
    LaurentSeries.coeff_mapCoeffAlgHom, ← map_add, ← HahnSeries.coeff_add, orbitParameter,
    orbitParameter, orbitParameter, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) = 0 <;> simp [hj]

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hroot hev htor hpos

/-- **Other coordinates on a Whittaker orbit**: a loop over the affine space of the orbit, with
values in the orbit, is the universal point in other coordinates if constant points of the torus
scale its coordinates and it is the universal point on the coordinate axes. -/
theorem exists_orbitLoop_equiv {m : ι → ℤ}
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    {Q : Type u} [CommRing Q] [Algebra k Q]
    (ε : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k ≃ₐ[k] Q) {g : LoopGroup k H Q}
    (hg : ∀ φ : Q →ₐ[k] k, pointsMap k H (mapCoeffAlgHom φ) g ∈ D.monomials (D.orbitRoots b m 0))
    (hsc : ∀ (t : Multiplicative X →* k) (φ φ' : Q →ₐ[k] k),
      (∀ a, φ' (ε (MvPolynomial.X a)) = t (ofAdd (D.P.root a.1.1)) * φ (ε (MvPolynomial.X a))) →
      D.tor (HahnSeries.C.toMonoidHom.comp t) * pointsMap k H (mapCoeffAlgHom φ) g *
        (D.tor (HahnSeries.C.toMonoidHom.comp t))⁻¹ = pointsMap k H (mapCoeffAlgHom φ') g)
    (hax : ∀ (φ : Q →ₐ[k] k) (a), (∀ a' ≠ a, φ (ε (MvPolynomial.X a')) = 0) →
      pointsMap k H (mapCoeffAlgHom φ) g = D.x a.1.1
        (HahnSeries.single ((a.2 : ℤ) - m a.1.1) (φ (ε (MvPolynomial.X a))))) :
    ∃ e : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k ≃ₐ[k] Q,
      (pointsMap k H (mapCoeffAlgHom (e : _ →ₐ[k] Q)) (D.orbitLoop b m 0 k))⁻¹ * g ∈
        (ArcGroup.toLoopGroup k H Q).range := by
  classical
  have h0 : D.orbitPoint b m (0 : X →+ ℤ) k = D.orbitLoop b m 0 k := by
    rw [CellDatum.orbitPoint, ofAdd_zero, map_one]
    exact (congrArg _ (map_one (pointsMap k H (mapCoeffAlgHom (Algebra.ofId k _))))).trans
      (mul_one _)
  have huniq {f f' : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k →ₐ[k] k}
      (h : (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m 0 k))⁻¹ *
        pointsMap k H (mapCoeffAlgHom f') (D.orbitLoop b m 0 k) ∈
          (ArcGroup.toLoopGroup k H k).range) : f = f' := by
    refine (existsUnique_orbitPoint D F hroot hev htor b hpos (S := k) (A := k) 0 hm
      fun ψ => ⟨_, D.map_orbitLoop_mem_monomials b (ψ.comp f'), ?_⟩).unique (h0.symm ▸ h) ?_
    · rw [pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp, h0]
      simp
    · rw [h0]
      exact (inv_mul_cancel (pointsMap k H (mapCoeffAlgHom f') (D.orbitLoop b m 0 k))) ▸ one_mem _
  have : Algebra.FiniteType k Q := .equiv inferInstance ε
  have : IsReduced Q := isReduced_of_injective ε.symm ε.symm.injective
  obtain ⟨f, hf, -⟩ := existsUnique_orbitPoint D F hroot hev htor b hpos (S := k) 0 hm
    (g := g) fun φ => ⟨_, hg φ, by simp⟩
  rw [h0] at hf
  let φ (x : D.OrbitIndex b m (0 : X →+ ℤ) → k) : Q →ₐ[k] k := (aeval x).comp (ε.symm : Q →ₐ[k] _)
  have hφ (x : D.OrbitIndex b m (0 : X →+ ℤ) → k) (a) : φ x (ε (MvPolynomial.X a)) = x a := by
    simp [φ]
  have hf' (x : D.OrbitIndex b m (0 : X →+ ℤ) → k) :
      (pointsMap k H (mapCoeffAlgHom ((φ x).comp f)) (D.orbitLoop b m 0 k))⁻¹ *
        pointsMap k H (mapCoeffAlgHom (φ x)) g ∈ (ArcGroup.toLoopGroup k H k).range := by
    have := map_mem_range_toLoopGroup hf (φ x)
    rwa [map_mul, map_inv, pointsMap_pointsMap] at this
  obtain ⟨z, hz⟩ := b.exists_forall_root'_pos
  have hb : Function.Bijective ((ε.symm : Q →ₐ[k] _).comp f) := bijective_of_scaling
      (w := fun a => (D.P.root' a.1.1 z).toNat) (fun a => Int.lt_toNat.2 (hz _ a.1.2))
      (fun a s hs x => ?_) fun a a' => coeff_single_eq_of_forall_eval (fun x => ?_) 1
  · exact ⟨.ofBijective f ((ε.symm.bijective.of_comp_iff' f).1 hb), hf⟩
  · let t : Multiplicative X →* k := cocharacterPoint (D.P.toLinearMap.flip z) (Units.mk0 s hs)
    have ht (i : {i // b.IsPos i}) : t (ofAdd (D.P.root i)) = s ^ (D.P.root' i.1 z).toNat := by
      refine (cocharacterPoint_apply _ _ _).trans ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hz i.1 i.2).le
      change ((Units.mk0 s hs ^ D.P.root' i.1 z : kˣ) : k) = _
      rw [hn, zpow_natCast, Int.toNat_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
    have hT : D.tor (HahnSeries.C.toMonoidHom.comp t) ∈ (ArcGroup.toLoopGroup k H k).range :=
      D.torusArcs_le_range ⟨_, fun x => LaurentSeries.single_mem_degreeGE 0 (t x), rfl⟩
    have h1 := mul_mem (mul_mem hT (hf' x)) (inv_mem hT)
    have h2 := hf' fun a' => s ^ (D.P.root' a'.1.1 z).toNat * x a'
    rw [← MulAut.conj_apply, map_mul, map_inv, MulAut.conj_apply, MulAut.conj_apply,
      hsc t _ (φ fun a' => s ^ (D.P.root' a'.1.1 z).toNat * x a') fun a' => by rw [hφ, hφ, ht],
      D.tor_map_orbitLoop b (f' := aeval fun a => t (ofAdd (D.P.root a.1.1)) *
        φ x (f (MvPolynomial.X a))) t fun a' => by simp] at h1
    have h3 := mul_mem h1 (inv_mem h2)
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h3
    have h4 := DFunLike.congr_fun (huniq h3) (MvPolynomial.X a)
    simpa [φ, aeval_eq_eval, ht a.1] using h4.symm
  · have h1 := hf' (Pi.single a' x)
    rw [hax _ a' fun a ha => by rw [hφ, Pi.single_eq_of_ne ha], hφ, Pi.single_eq_same,
      show D.x _ _ = _ from ((D.map_orbitLoop_single b hpos (f := aeval (Pi.single a' x : _ → k))
        (a := a') fun a ha => by simp [Pi.single_eq_of_ne ha]).trans (by simp)).symm] at h1
    have h2 := DFunLike.congr_fun (huniq h1) (MvPolynomial.X a)
    simpa [φ, aeval_eq_eval] using h2

/-- **Loops with higher poles**: if `m ≤ M`, then the loops of the orbit for `M` are, up to arcs,
products of the loops over the coordinates with `n < -m β` and the loops of the orbit for `m`. -/
theorem exists_orbitLoop_mul {m M : ι → ℤ}
    (hM : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → M i + M j ≤ M l)
    (hle : ∀ i, b.IsPos i → m i ≤ M i) :
    ∃ (I : Type u) (_ : Finite I)
      (f : MvPolynomial (D.OrbitIndex b M (0 : X →+ ℤ)) k →ₐ[k] MvPolynomial I k)
      (e : MvPolynomial (D.OrbitIndex b M (0 : X →+ ℤ)) k ≃ₐ[k]
        MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) (MvPolynomial I k)),
      (∀ a, -m a.1.1 ≤ (a.2 : ℤ) - M a.1.1 → f (MvPolynomial.X a) = 0) ∧
      (pointsMap k H (mapCoeffAlgHom (e : _ →ₐ[k] _)) (D.orbitLoop b M 0 k))⁻¹ *
          (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _))
              (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b M 0 k)) *
            D.orbitLoop b m 0 (MvPolynomial I k)) ∈ (ArcGroup.toLoopGroup k H _).range := by
  classical
  have hsub : D.orbitRoots b m (0 : X →+ ℤ) ⊆ D.orbitRoots b M 0 :=
    fun p hp => ⟨hp.1, (neg_le_neg (hle _ hp.1)).trans hp.2.1, hp.2.2⟩
  let I : Type u := ↥(D.orbitRoots b M (0 : X →+ ℤ) \ D.orbitRoots b m 0)
  let σ : D.OrbitIndex b m (0 : X →+ ℤ) ⊕ I ≃ D.OrbitIndex b M (0 : X →+ ℤ) :=
    ((D.orbitIndexEquiv b m 0).sumCongr (Equiv.refl _)).trans
      ((Equiv.Set.sumDiffSubset hsub).trans (D.orbitIndexEquiv b M 0).symm)
  have hσ (a) : ((σ (.inl a)).1.1, ((σ (.inl a)).2 : ℤ) - M (σ (.inl a)).1.1) =
      (a.1.1, a.2 - m a.1.1) :=
    congrArg Subtype.val ((D.orbitIndexEquiv b M 0).apply_symm_apply _)
  have hσ' (i : I) : ((σ (.inr i)).1.1, ((σ (.inr i)).2 : ℤ) - M (σ (.inr i)).1.1) = i.1 :=
    congrArg Subtype.val ((D.orbitIndexEquiv b M 0).apply_symm_apply _)
  let ε := (renameEquiv k σ.symm).trans (sumAlgEquiv k (D.OrbitIndex b m (0 : X →+ ℤ)) I)
  let f : MvPolynomial (D.OrbitIndex b M (0 : X →+ ℤ)) k →ₐ[k] MvPolynomial I k :=
    aeval fun a => Sum.elim (fun _ => 0) MvPolynomial.X (σ.symm a)
  let g := pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k)
    (MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) (MvPolynomial I k))))
      (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b M 0 k)) *
    D.orbitLoop b m 0 (MvPolynomial I k)
  have hε (a) : ε (MvPolynomial.X (σ (.inl a))) = MvPolynomial.X a := by simp [ε]
  have hval (φ : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) (MvPolynomial I k) →ₐ[k] k) :
      ∃ φ₁ : MvPolynomial (D.OrbitIndex b M (0 : X →+ ℤ)) k →ₐ[k] k,
        pointsMap k H (mapCoeffAlgHom φ) g =
          pointsMap k H (mapCoeffAlgHom φ₁) (D.orbitLoop b M 0 k) *
            pointsMap k H (mapCoeffAlgHom φ) (D.orbitLoop b m 0 (MvPolynomial I k)) ∧
        (∀ a, φ₁ (MvPolynomial.X (σ (.inl a))) = 0) ∧
        ∀ i, φ₁ (MvPolynomial.X (σ (.inr i))) = φ (ε (MvPolynomial.X (σ (.inr i)))) := by
    refine ⟨φ.comp ((IsScalarTower.toAlgHom k _ _).comp f), ?_, fun a => ?_, fun i => ?_⟩
    · rw [map_mul, pointsMap_pointsMap, pointsMap_pointsMap]
      rfl
    · simp [f]
    · simp [f, ε]
  have hf (a) : f (MvPolynomial.X (σ (.inl a))) = 0 := by simp [f]
  have hI : Finite I := .of_injective _ (σ.injective.comp Sum.inr_injective)
  have hU : D.monomials (D.orbitRoots b m (0 : X →+ ℤ)) ≤ D.monomials (D.orbitRoots b M 0) :=
    CellDatum.monomials_mono hsub
  obtain ⟨e, he⟩ : ∃ e : MvPolynomial (D.OrbitIndex b M (0 : X →+ ℤ)) k ≃ₐ[k]
        MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) (MvPolynomial I k),
      (pointsMap k H (mapCoeffAlgHom (e : _ →ₐ[k] _)) (D.orbitLoop b M 0 k))⁻¹ * g ∈
        (ArcGroup.toLoopGroup k H _).range := by
    clear_value f g ε σ
    refine exists_orbitLoop_equiv F hroot hev htor hpos hM ε (fun φ => ?_) (fun t φ φ' h => ?_)
      fun φ a ha => ?_
    · obtain ⟨φ₁, h, -⟩ := hval φ
      exact h ▸ mul_mem (D.map_orbitLoop_mem_monomials b φ₁)
        (hU (D.map_orbitLoop_mem_monomials b φ))
    · obtain ⟨φ₁, h₁, h₂, h₃⟩ := hval φ
      obtain ⟨φ₁', h₁', h₂', h₃'⟩ := hval φ'
      rw [h₁, h₁', ← D.tor_map_orbitLoop b (f := φ₁) (f' := φ₁') t fun a => ?_,
        ← D.tor_map_orbitLoop b (f := φ) (f' := φ') t fun a => ?_]
      · group
      · rw [← hε, h, hε, show (σ (.inl a)).1.1 = a.1.1 from congrArg Prod.fst (hσ a)]
      · obtain ⟨a | i, rfl⟩ := σ.surjective a
        · rw [h₂, h₂', mul_zero]
        · rw [h₃, h₃', h]
    · obtain ⟨φ₁, h₁, h₂, h₃⟩ := hval φ
      rw [h₁]
      obtain ⟨a | i, rfl⟩ := σ.surjective a
      · rw [D.map_orbitLoop_eq_one b fun a' => ?_, one_mul,
          D.map_orbitLoop_single b hpos (a := a) fun a' h => ?_, hε]
        · rw [show ((σ (.inl a)).2 : ℤ) - M (σ (.inl a)).1.1 = _ from congrArg Prod.snd (hσ a),
            show (σ (.inl a)).1.1 = _ from congrArg Prod.fst (hσ a)]
        · rw [← hε, ha _ fun h' => h (Sum.inl_injective (σ.injective h'))]
        · obtain ⟨a' | i, rfl⟩ := σ.surjective a'
          · exact h₂ a'
          · rw [h₃, ha _ fun h' => Sum.inr_ne_inl (σ.injective h')]
      · rw [D.map_orbitLoop_eq_one b (f := φ) fun a' => ?_, mul_one,
          D.map_orbitLoop_single b hpos (a := σ (.inr i)) fun a' h => ?_, h₃]
        · obtain ⟨a' | i', rfl⟩ := σ.surjective a'
          · exact h₂ a'
          · rw [h₃, ha _ h]
        · rw [← hε, ha _ fun h' => Sum.inl_ne_inr (σ.injective h')]
  refine ⟨I, hI, f, e, fun a ha => ?_, he⟩
  obtain ⟨a | i, rfl⟩ := σ.surjective a
  · exact hf a
  · refine absurd ⟨i.2.1.1, ?_, i.2.1.2.2⟩ i.2.2
    rw [← hσ' i]
    exact ha

/-- **Loops in `N` keep the orbits**: families of loops in `N` with poles of order at most `M` carry
a sufficiently dominant translation into its orbit. -/
theorem exists_orbitLoop_of_mem {M : ι → ℤ} {q : ℤ} (hq : 0 < q) {w : X →+ ℤ}
    (hw : ∀ i, D.P.root' i w = q * M i) {κ : X →+ ℤ} (hκ : ∀ j ∈ b.support, 0 < M j + D.P.root' j κ)
    {S : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [IsReduced S]
    {g : LoopGroup k H S} (hg : ∀ φ : S →ₐ[k] k, pointsMap k H (mapCoeffAlgHom φ) g ∈
      D.monomials {p | b.IsPos p.1 ∧ -M p.1 ≤ p.2}) :
    ∃ f : MvPolynomial (D.OrbitIndex b M κ) k →ₐ[k] S,
      (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b M κ k) *
        constantLoop k H (.of k S) (D.tpow (ofAdd κ)))⁻¹ *
          (g * constantLoop k H (.of k S) (D.tpow (ofAdd κ))) ∈
            (ArcGroup.toLoopGroup k H S).range := by
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨S₀, z, r, hr, hz, hA, -⟩ := D.exists_characterPoint b hq hw
  refine exists_orbitLoop_inv_mul D F hroot hev htor b hpos ρ hq hw fun φ => ?_
  have h := D.exists_moving_mul_of_mem b hr hz κ ((iSup₂_le fun p hp =>
    CellDatum.monomialRoot_le_monomials ((hA p.1 p.2).2 ?_) :
      D.monomials {p | b.IsPos p.1 ∧ -M p.1 ≤ p.2} ≤ _) (hg φ))
  · rw [CellDatum.movingRoots_eq_orbitRoots hq hw hA hκ] at h
    rw [map_mul, show pointsMap k H (mapCoeffAlgHom φ) (constantLoop k H (.of k S) _) = _ from
      (map_constantLoop k H (CommAlgCat.ofHom φ) _).trans (constantLoop_self k H _)]
    exact h
  · have := hp.2
    rcases (show 0 ≤ p.2 + M p.1 by omega).eq_or_lt with h | h
    · exact .inr ⟨h.symm, hp.1⟩
    · exact .inl h

/-- **Higher poles along the simple roots**: loops in `N` with poles of order at most `c` times the
heights are, up to arcs, products of loops over a polynomial ring and the loops with poles of order
at most the heights.  The first ones have no residues along the simple roots, and they carry the
smaller orbits of dominant translations into the larger ones. -/
theorem exists_orbitLoop_smul {c : ℕ} (hc : 1 ≤ c) :
    ∃ (I : Type u) (_ : Finite I) (u : LoopGroup k H (MvPolynomial I k)),
      (∀ κ : X →+ ℤ, (∀ j ∈ b.support, 0 ≤ D.P.root' j κ) →
        ∃ f : MvPolynomial (D.OrbitIndex b (c • b.height) κ) k →ₐ[k]
            MvPolynomial (D.OrbitIndex b b.height κ) (MvPolynomial I k),
          (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b (c • b.height) κ k) *
              constantLoop k H (.of k _) (D.tpow (ofAdd κ)))⁻¹ *
            (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _)) u *
              D.orbitLoop b b.height κ (MvPolynomial I k) *
                constantLoop k H (.of k _) (D.tpow (ofAdd κ))) ∈
                  (ArcGroup.toLoopGroup k H _).range) ∧
      ∃ e : MvPolynomial (D.OrbitIndex b (c • b.height) (0 : X →+ ℤ)) k ≃ₐ[k]
          MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) (MvPolynomial I k),
        (pointsMap k H (mapCoeffAlgHom (e : _ →ₐ[k] _)) (D.orbitLoop b (c • b.height) 0 k))⁻¹ *
            (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _)) u *
              D.orbitLoop b b.height 0 (MvPolynomial I k)) ∈ (ArcGroup.toLoopGroup k H _).range ∧
        e (D.residueCharacter b (c • b.height) 0 k) =
          D.orbitCharacter b b.height 0 (MvPolynomial I k) := by
  classical
  have hM (i : ι) : (c • b.height) i = c * b.height i := nsmul_eq_mul _ _
  have hle (i : ι) (hi : b.IsPos i) : b.height i ≤ (c • b.height) i := by
    have := b.isPos_iff.1 hi
    rw [hM]
    nlinarith
  obtain ⟨I, hI, f, e, hf, he⟩ := exists_orbitLoop_mul F hroot hev htor hpos (m := b.height)
    (M := c • b.height) (fun i j l hl => by rw [hM, hM, hM, b.height_add hl, mul_add]) hle
  have hfr : f (D.residueCharacter b (c • b.height) 0 k) = 0 := by
    rw [CellDatum.residueCharacter, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← LaurentSeries.coeff_mapCoeffAlgHom, CellDatum.mapCoeff_orbitParameter,
      HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_pos trivial, HahnSeries.coeff_single]
    split_ifs with hj
    · exact hf _ (hj ▸ (congrArg Neg.neg (b.height_one_of_mem_support i.2)).le)
    · rfl
  let y : X →+ ℤ := (c : ℤ) • ∑ᶠ (l) (_ : b.IsPos l), D.P.coroot l
  have hy (i : ι) : D.P.root' i y = 2 * (c • b.height) i := by
    have := b.toLinearMap_root_sum_posCoroot i
    rw [map_smul, RootPairing.root', this, smul_eq_mul, hM]
    ring
  refine ⟨I, hI, _, fun κ hκ => ?_, e, he, eq_of_forall_algHom (k := k) fun φ => ?_⟩
  · have : Algebra.FiniteType k (MvPolynomial (D.OrbitIndex b b.height κ) (MvPolynomial I k)) :=
      .equiv inferInstance (sumAlgEquiv k (D.OrbitIndex b b.height κ) I)
    refine exists_orbitLoop_of_mem F hroot hev htor hpos two_pos hy (fun j hj => ?_) fun φ => ?_
    · have := hκ j hj
      rw [hM, b.height_one_of_mem_support hj]
      omega
    · rw [map_mul, pointsMap_pointsMap, pointsMap_pointsMap]
      have h₁ : D.orbitRoots b (c • b.height) 0 ⊆ {p | b.IsPos p.1 ∧ -(c • b.height) p.1 ≤ p.2} :=
        fun p hp => ⟨hp.1, hp.2.1⟩
      have h₂ : D.orbitRoots b b.height κ ⊆ {p | b.IsPos p.1 ∧ -(c • b.height) p.1 ≤ p.2} :=
        fun p hp => ⟨hp.1, (neg_le_neg (hle _ hp.1)).trans hp.2.1⟩
      exact mul_mem (CellDatum.monomials_mono h₁ (D.map_orbitLoop_mem_monomials b
        (φ.comp ((IsScalarTower.toAlgHom k _ _).comp f))))
          (CellDatum.monomials_mono h₂ (D.map_orbitLoop_mem_monomials b φ))
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  let z : X →+ ℤ := (2 : ℤ) • y
  have hz (i : ι) : D.P.root' i z = 4 * c * b.height i := by
    rw [map_smul, hy, hM, smul_eq_mul]
    ring
  obtain ⟨ψ, hadd, hx, hψ⟩ := D.exists_character (S := 2) (δ := 2 * c) (z := z) b b.height
    fun j hj => by rw [hz, b.height_one_of_mem_support hj]; linarith
  have hU (u) (hu : u ∈ D.monomials (D.orbitRoots b (c • b.height) 0)) : D.IsDeep 2 (2 * c) z u :=
    CellDatum.isDeep_of_mem_monomials (by positivity) (fun p hp => by
      have h1 := hp.2.1
      have h2 := b.isPos_iff.1 hp.1
      rw [hM] at h1
      rw [hz]
      nlinarith) hu
  have hval := fun {m : ι → ℤ} {S : Type u} [CommRing S] [Algebra k S] =>
    D.map_orbitLoop_of_additive b hpos (fun g hg g' hg' => hadd g g' (hU g hg) (hU g' hg'))
      (n := -1) (fun i r => by
        rw [hx]
        split_ifs with hi
        · rw [b.height_one_of_mem_support hi]
        · rfl) (m := m) (ν := 0) (S := S)
  have hm : D.monomials (D.orbitRoots b b.height (0 : X →+ ℤ)) ≤
      D.monomials (D.orbitRoots b (c • b.height) 0) :=
    CellDatum.monomials_mono fun p hp => ⟨hp.1, (neg_le_neg (hle _ hp.1)).trans hp.2.1, hp.2.2⟩
  let φ' := φ.comp ((IsScalarTower.toAlgHom k (MvPolynomial I k) _).comp f)
  let e' : MvPolynomial (D.OrbitIndex b (c • b.height) (0 : X →+ ℤ)) k →ₐ[k] k := φ.comp e
  have h1 : (pointsMap k H (mapCoeffAlgHom e') (D.orbitLoop b (c • b.height) 0 k))⁻¹ *
        (pointsMap k H (mapCoeffAlgHom φ') (D.orbitLoop b (c • b.height) 0 k) *
          pointsMap k H (mapCoeffAlgHom φ) (D.orbitLoop b b.height 0 (MvPolynomial I k))) ∈
            (ArcGroup.toLoopGroup k H k).range := by
    have := map_mem_range_toLoopGroup he φ
    rwa [map_mul, map_inv, pointsMap_pointsMap, map_mul, pointsMap_pointsMap,
      pointsMap_pointsMap] at this
  have h2 := hψ 0 (fun j hj => by simp [b.height_one_of_mem_support hj]) _ h1
  have ha := D.map_orbitLoop_mem_monomials b e'
  have hu := D.map_orbitLoop_mem_monomials b φ'
  have hn := hm (D.map_orbitLoop_mem_monomials b φ)
  have h3 := hadd _ _ (hU _ ha) (hU _ (mul_mem (inv_mem ha) (mul_mem hu hn)))
  rw [ofAdd_zero, map_one, one_mul, inv_one, mul_one] at h2
  rw [mul_inv_cancel_left, h2, add_zero, hadd _ _ (hU _ hu) (hU _ hn), hval le_rfl, hval le_rfl,
    hval hm] at h3
  have h4 : φ' (D.residueCharacter b (c • b.height) 0 k) = 0 := by
    change φ (IsScalarTower.toAlgHom k (MvPolynomial I k) _ (f _)) = 0
    rw [hfr, map_zero, map_zero]
  exact h3.symm.trans ((congrArg₂ _ h4 (congrArg φ (D.residueCharacter_height b 0 _))).trans
    (zero_add _))

end SatakeTheory.MainEquivalence
