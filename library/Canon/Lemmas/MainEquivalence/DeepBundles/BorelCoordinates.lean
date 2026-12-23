import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalScaling
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedCoordinates

/-!
# Coordinates of the twisted radical of a Borel subgroup

A torsor under the maximal torus of a Borel subgroup twists the unipotent radical. The points of the
twisted radical have one coordinate for each positive root, a section of the line of the root.

## Main results

* `MainEquivalence.exists_twistedCoordinates_borel`
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open PositiveGradedBialgebra.CharacterAction (conjugation)
open ClassicalLanglands.BunG (TwoChartTorsor)

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {R : Type u} [CommRing R] [Algebra k R]

section Points

variable (hP : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hr in
/-- The points of the radical have no part in the torus. -/
theorem comap_radicalRestriction (n : Points k (H ⧸ P.radical) R) :
    Points.comap r (Points.comap P.radicalRestriction n) = 1 := by
  refine Points.toAlgHom_injective (AlgHom.ext fun f => ?_)
  have h : subgroupPoints P.borel (Points.comap P.radicalRestriction n) =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) 1 * subgroupPoints P.radical n := by
    rw [torusPoint_one, one_mul]
    rfl
  refine (P.pointHom_eq_lift (r := (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) hr h f).trans
    (Eq.trans ?_ (pointHom_one f).symm)
  exact DFunLike.congr_fun (algHom_ext_single (φ := AddMonoidAlgebra.lift k R Λ 1)
    (ψ := (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k _)) fun y => by simp) f

/-- Different points of the radical are different points of the Borel subgroup. -/
theorem injective_comap_radicalRestriction : Function.Injective
    (Points.comap P.radicalRestriction : Points k (H ⧸ P.radical) R → Points k (H ⧸ P.borel) R) :=
  fun _ _ h => subgroupPoints_injective _ (congrArg (subgroupPoints P.borel) h)

include hP hr in
/-- A point of a Borel subgroup without part in the torus is a point of the radical. -/
theorem exists_comap_radicalRestriction_eq {g : Points k (H ⧸ P.borel) R}
    (hg : Points.comap r g = 1) :
    ∃ n : Points k (H ⧸ P.radical) R, Points.comap P.radicalRestriction n = g := by
  obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hP
    (r := (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) hr g
  refine ⟨n, subgroupPoints_injective _ ?_⟩
  have h : (((pointHom g).comp (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel) :
      AddMonoidAlgebra k Λ →* R).comp (AddMonoidAlgebra.of k Λ)) = 1 := MonoidHom.ext fun x => by
    refine (congrArg (fun p => pointHom p (AddMonoidAlgebra.single x.toAdd 1)) hg).trans ?_
    rw [pointHom_one]
    simp
  rw [hn, h, torusPoint_one, one_mul]
  rfl

/-- Points of the radical are conjugate by a point of the torus if their coordinates differ by the
values of the characters. -/
theorem conj_iff_coord [DecidableEq Λ] {deg : Λ →+ ℤ}
    (hA : IsPositiveGrading deg (conjugation P.isNormalised_radical).grading) {I : Type*}
    (G : Generators (k := k) (conjugation P.isNormalised_radical).grading I)
    {s : Points k (AddMonoidAlgebra k Λ) R} {n n' : Points k (H ⧸ P.radical) R} :
    Points.comap P.torusRestriction s * Points.comap P.radicalRestriction n' =
        Points.comap P.radicalRestriction n * Points.comap P.torusRestriction s ↔
      ∀ i, G.coord n' i = G.coord n i * pointHom s (.single (-G.degree i) 1) := by
  let χ : Multiplicative Λ →* R :=
    (pointHom s : AddMonoidAlgebra k Λ →* R).comp (AddMonoidAlgebra.of k Λ)
  have hχ : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) χ =
      subgroupPoints P.borel (Points.comap P.torusRestriction s) :=
    Points.toAlgHom_injective (AlgHom.ext fun a => DFunLike.congr_fun (algHom_ext_single
      (φ := AddMonoidAlgebra.lift k R Λ χ) (ψ := pointHom s) fun y => by simp [χ]) (P.torus a))
  have hχ' : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (χ.comp invMonoidHom) =
      (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) χ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← torusPoint_mul, show χ.comp invMonoidHom * χ = 1 from MonoidHom.ext fun y => by
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, ← map_mul, invMonoidHom_apply,
          inv_mul_cancel, map_one, MonoidHom.one_apply], torusPoint_one])
  have hn (n : Points k (H ⧸ P.radical) R) : subgroupPoints P.borel
      (Points.comap P.radicalRestriction n) = subgroupPoints P.radical n := rfl
  rw [← (subgroupPoints_injective P.borel).eq_iff, map_mul, map_mul, hn, hn, ← hχ,
    ← eq_inv_mul_iff_mul_eq, ← mul_assoc]
  trans (conjugation P.isNormalised_radical).act (χ.comp invMonoidHom) n = n'
  · rw [← (subgroupPoints_injective P.radical).eq_iff, CharacterAction.subgroupPoints_act, hχ',
      inv_inv, eq_comm]
  · have h (i) : G.coord ((conjugation P.isNormalised_radical).act (χ.comp invMonoidHom) n) i =
        G.coord n i * pointHom s (.single (-G.degree i) 1) :=
      pointHom_act_of_mem _ _ n (G.elem_mem i)
    exact ⟨fun e i => by rw [← e, h], fun e => G.ext_coord hA fun i => by rw [h, e]⟩

end Points

section Twisted

variable [DecidableEq Λ] {deg : Λ →+ ℤ}
  (hA : IsPositiveGrading deg (conjugation P.isNormalised_radical).grading) {I : Type*}
  (G : Generators (k := k) (conjugation P.isNormalised_radical).grading I)
  {V : AffineTorsor k (AddMonoidAlgebra k Λ) R}

include hA in
/-- The points of the twisted radical are those whose coordinates are sections of the lines of the
positive roots. -/
theorem comap_mem_twistedPoints_iff (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {n : Points k (H ⧸ P.radical) V} :
    Points.comap P.radicalRestriction n ∈ twistedPoints P.torusRestriction r V ↔
      ∀ i, (fun _ => G.coord n i) ∈
        V.rows fun _ _ : Fin 1 => AddMonoidAlgebra.single (-G.degree i) (1 : k) := by
  rw [mem_twistedPoints_iff, and_iff_right (comap_radicalRestriction hr n), mul_assoc,
    eq_inv_mul_iff_mul_eq, Points.pointsMap_comap, Points.pointsMap_comap, conj_iff_coord hA G]
  refine forall_congr' fun i => Iff.trans ?_
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).symm
  have h : G.coord (pointsMap k _ Algebra.TensorProduct.includeLeft n) i *
      pointHom (structurePoint V) (.single (-G.degree i) 1) =
        G.coord n i ⊗ₜ[k] AddMonoidAlgebra.single (-G.degree i) 1 := by
    change (G.coord n i ⊗ₜ[k] 1) * (1 ⊗ₜ[k] AddMonoidAlgebra.single (-G.degree i) 1) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h, forall_const, Fintype.sum_unique]
  rfl

variable (hP : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

/-- A point of the twisted radical, as a point of the radical. -/
def radicalPart : twistedPoints P.torusRestriction r V →* Points k (H ⧸ P.radical) V :=
  MonoidHom.mk' (fun g => (exists_comap_radicalRestriction_eq hP hr g.2.1).choose) fun g h =>
    injective_comap_radicalRestriction <|
      (exists_comap_radicalRestriction_eq hP hr (g * h).2.1).choose_spec.trans (by
        rw [map_mul, (exists_comap_radicalRestriction_eq hP hr g.2.1).choose_spec,
          (exists_comap_radicalRestriction_eq hP hr h.2.1).choose_spec]
        rfl)

omit [DecidableEq Λ] in
/-- The defining property of `radicalPart`. -/
theorem comap_radicalPart (g : twistedPoints P.torusRestriction r V) :
    Points.comap P.radicalRestriction (radicalPart hP hr g) = (g : Points k (H ⧸ P.borel) V) :=
  (exists_comap_radicalRestriction_eq hP hr g.2.1).choose_spec

/-- A coordinate of a point of the twisted radical. -/
def radicalCoord (g : twistedPoints P.torusRestriction r V) (i : I) :
    V.rows fun _ _ : Fin 1 => AddMonoidAlgebra.single (-G.degree i) (1 : k) :=
  ⟨fun _ => G.coord (radicalPart hP hr g) i, (comap_mem_twistedPoints_iff hA G hr).1
    (by rw [comap_radicalPart]; exact g.2) i⟩

variable [CharZero k] {D : Type*} (e : D ≃ I)

/-- The coordinates of the points of the twisted radical are triangular. -/
theorem isTriangular_radicalCoord : IsTriangular (fun d => (deg (G.degree (e d))).toNat)
    fun (g : twistedPoints P.torusRestriction r V) d => radicalCoord hA G hP hr g (e d) := by
  have hag {d : D} {g g' : twistedPoints P.torusRestriction r V}
      (h : ∀ c, (deg (G.degree (e c))).toNat < (deg (G.degree (e d))).toNat →
        radicalCoord hA G hP hr g (e c) = radicalCoord hA G hP hr g' (e c)) :
      G.Agree (deg := deg) (deg (G.degree (e d))) (radicalPart hP hr g) (radicalPart hP hr g') :=
    fun i hi => by
      obtain ⟨c, rfl⟩ := e.surjective i
      have := G.zero_lt_deg_degree hA (e c)
      exact congrFun (congrArg Subtype.val (h c (by omega))) 0
  refine ⟨⟨fun g g' h => ?_, fun v => ?_⟩, ?_, fun {d g g' h h'} hg hh => ?_⟩
  · refine Subtype.ext ((comap_radicalPart hP hr g).symm.trans ((congrArg _
      (G.ext_coord hA fun i => ?_)).trans (comap_radicalPart hP hr g')))
    obtain ⟨d, rfl⟩ := e.surjective i
    exact congrFun (congrArg Subtype.val (congrFun h d)) 0
  · let n := (G.pointsEquiv hA).symm fun i => (v (e.symm i) : Fin 1 → V) 0
    have hn (d : D) : G.coord n (e d) = (v d : Fin 1 → V) 0 :=
      (congrFun (G.coord_pointsEquiv_symm hA _) _).trans (by rw [e.symm_apply_apply])
    have hn' : Points.comap P.radicalRestriction n ∈ twistedPoints P.torusRestriction r V :=
      (comap_mem_twistedPoints_iff hA G hr).2 fun i => by
        obtain ⟨d, rfl⟩ := e.surjective i
        rw [hn]
        convert (v d).2 using 1
        exact funext fun j => by rw [Subsingleton.elim j 0]
    refine ⟨⟨_, hn'⟩, funext fun d => Subtype.ext (funext fun j => ?_)⟩
    rw [Subsingleton.elim j 0, ← hn]
    exact congrArg (G.coord · (e d)) (injective_comap_radicalRestriction
      (comap_radicalPart hP hr ⟨_, hn'⟩))
  · refine funext fun d => Subtype.ext (funext fun _ => ?_)
    exact (congrArg (G.coord · (e d)) (map_one (radicalPart hP hr))).trans (G.coord_one hA _)
  · refine Subtype.ext (funext fun _ => ?_)
    have h₁ := G.coord_mul_sub hA (hag hg) (hag hh)
    rw [← map_mul, ← map_mul] at h₁
    exact h₁

end Twisted

/-- **The twisted radical of a Borel subgroup has one coordinate for each positive root**, a section
of the line of the root. -/
theorem exists_twistedCoordinates_borel [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (P : BorelTorus k H Λ)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    ∃ (𝒞 : TwistedCoordinates P.torusRestriction r) (α : 𝒞.Level → Λ), Function.Injective α ∧
      Set.range α = P.positiveRoots ∧ ∀ d, 𝒞.rank d = 1 ∧
        ∀ a b, 𝒞.matrix d a b = AddMonoidAlgebra.single (-α d) 1 := by
  classical
  have hP := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨deg, I, _, G, hA, hG⟩ := P.exists_generators_radical hH
  obtain ⟨-, -, -, h₁, -⟩ := P.exists_isPositiveGrading_radical hH
  have hI {x : Λ} (hx : x ∈ P.positiveRoots) : Nat.card {i // G.degree i = x} = 1 :=
    (G.finrank_degreeDerivations hA x).symm.trans (h₁ x hx)
  let e := (Fintype.equivFin I).symm
  refine ⟨{
    Level := Fin (Fintype.card I)
    finite := inferInstance
    weight d := (deg (G.degree (e d))).toNat
    weight_pos d := by
      have := G.zero_lt_deg_degree hA (e d)
      omega
    rank _ := 1
    matrix d _ _ := AddMonoidAlgebra.single (-G.degree (e d)) 1
    isComatrix d := by
      refine ⟨fun _ _ => ?_, fun i j => ?_⟩
      · rw [Fintype.sum_unique, AddMonoidAlgebra.comul_single]
        simp
      · rw [if_pos (Subsingleton.elim i j)]
        simp
    coord V g d := radicalCoord hA G hP hr g (e d)
    isTriangular V := isTriangular_radicalCoord hA G hP hr e
    coord_mapTwisted φ g d := by
      refine Subtype.ext (funext fun _ => ?_)
      refine congrArg (G.coord · (e d)) (injective_comap_radicalRestriction
        (a₂ := pointsMap k _ φ.toAlgHom (radicalPart hP hr g)) ?_)
      rw [comap_radicalPart, ← Points.pointsMap_comap, comap_radicalPart]
      rfl
    exists_scaling E t := by
      let c := torusPoint (AlgHom.id k (AddMonoidAlgebra k Λ)) (characterValue deg t⁻¹)
      have hc : IsCentralPoint c := fun _ _ _ φ s => Units.ext (mul_comm _ _)
      obtain ⟨z, hz⟩ := hc.exists_familyHom E (i := P.torusRestriction) (r := r)
      refine ⟨z, fun g d => Subtype.ext (funext fun _ => ?_)⟩
      have h := (conj_iff_coord hA G (s := pointsMap k _ (paramHom E.P) c)
        (n := radicalPart hP hr g) (n' := radicalPart hP hr (mapTwisted z.homOverlap g))).1 (by
          rw [comap_radicalPart, comap_radicalPart]
          exact hz g) (e d)
      have ht : pointHom c (.single (-G.degree (e d)) 1) =
          ((t ^ (deg (G.degree (e d))).toNat :) : _) := by
        refine (AddMonoidAlgebra.lift_single _ _ _).trans ((one_smul _ _).trans ?_)
        rw [characterValue_apply, map_neg, zpow_neg, inv_zpow, inv_inv, ← zpow_natCast,
          Int.toNat_of_nonneg (G.zero_lt_deg_degree hA _).le]
      refine h.trans ((mul_comm _ _).trans ?_)
      change paramHom E.P (pointHom c _) * _ = _
      rw [ht, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def]
      rfl }, fun d => G.degree (e d), fun c d h => ?_, ?_, fun d => ⟨rfl, fun _ _ => rfl⟩⟩
  · have := Nat.card_eq_one_iff_unique.1 (hI (hG (e c)))
    exact e.injective (congrArg Subtype.val (this.1.elim ⟨e c, rfl⟩ ⟨e d, h.symm⟩))
  · refine (Set.range_subset_iff.2 fun d => hG (e d)).antisymm fun x hx => ?_
    obtain ⟨⟨i, hi⟩⟩ := (Nat.card_eq_one_iff_unique.1 (hI hx)).2
    exact ⟨e.symm i, (congrArg G.degree (e.apply_symm_apply i)).trans hi⟩

end MainEquivalence
