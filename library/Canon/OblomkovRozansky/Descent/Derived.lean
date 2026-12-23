import Canon.OblomkovRozansky.Descent.Sections
import Canon.OblomkovRozansky.Descent.Strict

/-!
# The descent of complexes to the free flag Hilbert scheme

The free flag Hilbert scheme is the quotient of the stable triples `(X, Y, v)` by the Borel subgroup
`B`.  A complex on it is a complex of `B`-equivariant modules on the triples.  A factorization of
zero on the triples is equivariant up to its corrections.  To descend it to the quotient, the
triples are written as the quotient of `B × 𝒵` by `c (b, z) = (b c⁻¹, c z)`, with `(b, z) ↦ b z` as
projection.  The derived quotient by this action keeps the left translations of `b`, and has no
corrections.

## Main definitions

* `OblomkovRozansky.borelQuotient S`: the derived quotient of `B × S`, without corrections.
* `OblomkovRozansky.equivariantSections n`: the complex of a factorization without corrections.
* `OblomkovRozansky.derivedDescent n`: the descent.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization MatrixFactorization.BorelSpace FurtherNotions

namespace OblomkovRozansky

variable {n : ℕ}

/-! ### The derived quotient -/

section Quotient

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n 1}
  {P Q : MixedFactorization S fun _ => 0}

/-- A field on `S` keeps the forms on the fibres of the action free of the generators of the copy of
`B` that is left over. -/
theorem act_fibreConst_join {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n 1) W} (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W')
    (f : S.Field W W') (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep ρ))
    {U : Finset (Root n 1)} (hU : U ≠ ∅) (V : Finset (Root n 1)) (z : (borelProduct S).Point) :
    (borelProduct S).act σ σ' ((forgetBorel S).comap f)
      ((actionProjection S).fibreConst ((forgetBorel S).pullRep ρ) w)
        (Root.join (actionProjection S).copy U V) z = 0 := by
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : ∃ V' : Finset (Root n 1), T = V'.map (Root.mapCopy (forgetBorel S).copies)
  · obtain ⟨V', rfl⟩ := hT
    obtain ⟨⟨x, y⟩, rfl⟩ := (actionProjection S).equiv.symm.surjective z
    have e : Root.join (actionProjection S).copy U V \
        V'.map (Root.mapCopy (forgetBorel S).copies) =
        Root.join (actionProjection S).copy U (V \ V') := by
      rw [Root.join, Root.join, Finset.union_sdiff_distrib, Finset.map_sdiff]
      exact congrArg (· ∪ _)
        (Finset.sdiff_eq_self_of_disjoint (Root.disjoint_outer_inner (1 : Fin 2) U V'))
    rw [e, Projection.fibreConst_join, if_neg hU, map_zero, smul_zero]
  · push Not at hT
    rw [Morphism.comap, Forms.comap_apply_of_forall_ne _ _ hT, Pi.zero_apply, map_zero, map_zero,
      LinearMap.zero_apply, smul_zero]

/-- The derived quotient has no corrections. -/
theorem diff_strictObj_of_ne {T : Finset (Root n 1)} (hT : T ≠ ∅) : (strictObj P).diff T = 0 := by
  refine funext fun z => LinearMap.ext fun w => Subtype.ext (funext fun V => funext fun y => ?_)
  refine (congrArg (fun v : P.carrier => Root.joinSign (actionProjection S).copy T V • v) ?_).trans
    (smul_zero _)
  exact (congrArg₂ (fun v v' : P.carrier => v + v')
    ((actionProjection S).ceOn_copy_fibreConst_join w hT V _)
    (act_fibreConst_join P.sign P.sign P.diff w hT V _)).trans (add_zero _)

theorem field_strictMap_of_ne (f : P ⟶ Q) {T : Finset (Root n 1)} (hT : T ≠ ∅) :
    (strictMap f).field T = 0 :=
  funext fun _ => LinearMap.ext fun w => Subtype.ext (funext fun V => funext fun _ =>
    (congrArg (fun v : Q.carrier => Root.joinSign (actionProjection S).copy T V • v)
      (act_fibreConst_join P.sign Q.sign f.field w hT V _)).trans (smul_zero _))

variable (S) in
/-- A factorization of zero on `S`, pulled back to `B × S` along `(b, z) ↦ z`, and the derived
quotient of this by `c (b, z) = (b c⁻¹, c z)`, pushed forward to `S` along `(b, z) ↦ b z`.  It
commutes with `B` without corrections. -/
def borelQuotient : MixedFactorization S (fun _ => 0) ⥤ StrictFactorization S fun _ => 0 where
  obj P := ⟨strictObj P, fun _ hT => diff_strictObj_of_ne hT⟩
  map f := ⟨strictMap f, fun _ hT => field_strictMap_of_ne f hT⟩
  map_id _ := Subtype.ext strictMap_id
  map_comp f g := Subtype.ext (strictMap_comp f g)

end Quotient

/-! ### The descent -/

theorem isStrict_diff {S : BorelSpace Unit unitFunctions n 1}
    (P : StrictFactorization S fun _ => 0) : IsStrict P.1.rep P.1.rep 1 P.1.diff := fun h z w =>
  (EquivariantFactorization.diff_smul_of_strict P.2 h z w).trans (by rw [zpow_one])

variable (n) in
/-- The regular sections of a factorization of zero on the triples that commutes with `B`, a complex
of `B`-equivariant modules. -/
def equivariantSections : StrictFactorization (freeTripleSpace n) (fun _ => 0) ⥤
    PeriodicComplex n where
  obj P := sectionsComplex P.1 (isStrict_diff P)
  map f :=
    { linear := pointwise (f.1.field ∅) (f.1.homogeneous.regular ∅)
      map_rep h m := Subtype.ext (funext fun z => by
        have e := StrictFactorization.hom_smul f h (h⁻¹ • z) (m.1 (h⁻¹ • z))
        rwa [smul_inv_smul] at e)
      map_sign m := Subtype.ext (funext fun z => sign_field_empty f.1 z (m.1 z))
      map_differential m := Subtype.ext (funext fun z => field_diff_empty f.1 m.2 z) }
  map_id P := PeriodicComplex.Hom.ext (LinearMap.ext fun m => Subtype.ext (funext fun z =>
    id_field_empty P.1 z (m.1 z)))
  map_comp f g := PeriodicComplex.Hom.ext (LinearMap.ext fun m => Subtype.ext (funext fun z =>
    comp_field_empty f.1 g.1 z (m.1 z)))

/-- Homotopic maps are equal after the descent. -/
theorem map_borelQuotient_of_homotopic
    {P Q : MixedFactorization (freeTripleSpace n) fun _ => 0} {f g : P ⟶ Q}
    (hfg : EquivariantFactorization.homotopic f g) :
    (borelQuotient _ ⋙ equivariantSections n ⋙ (stableQuasiIsos n).Q).map f =
      (borelQuotient _ ⋙ equivariantSections n ⋙ (stableQuasiIsos n).Q).map g := by
  obtain ⟨k, hk, e⟩ := hfg
  refine PeriodicComplex.Q_map_eq_of_homotopy _ _
    (pointwise (strictField hk ∅) ((isHomogeneous_strictField hk).regular ∅))
    (fun h m => Subtype.ext (funext fun z => ?_)) (fun m => Subtype.ext (funext fun z => ?_))
    fun m => Subtype.ext (funext fun z => ?_)
  · refine (congrArg ((h.2.2.2 : ℂ) • ·)
      ((isStrict_strictField hk).apply_rep h z (m.1 (h⁻¹ • z)))).trans ?_
    rw [zpow_neg_one]
    exact smul_inv_smul₀ h.2.2.2.ne_zero _
  · have h : (strictObj Q).sign (strictField hk ∅ z (m.1 z)) =
        -strictField hk ∅ z ((strictObj P).sign (m.1 z)) := by
      simpa using (isHomogeneous_strictField hk).parity ∅ z (m.1 z)
    exact h
  · have h := congrFun (congrFun (act_sub_strict hk e (single_mem_cochains ∅ m.2)) ∅) z
    simp only [Pi.add_apply, act_apply_empty, total_apply_empty] at h
    exact h

/-- The descent of complexes from the triples `(X, Y, v)` to their quotient by the Borel subgroup
`B`, the free flag Hilbert scheme.

A factorization of zero on the triples `𝒵` is a complex that is `B`-equivariant up to its
corrections `∂`.  It descends to the derived quotient of `B × 𝒵` by `c (b, z) = (b c⁻¹, c z)`, where
`B` still acts by left translations of `b`: the part that the torus fixes in the
Chevalley–Eilenberg cochains of the unipotent radical on `B × 𝒵`, with the differential
`D + d_ce + ∂`.  This is a complex of `B`-equivariant modules over the functions of `b z`.  If `D`
commutes with `B` and `∂` is zero, it is isomorphic to the complex of the sections on `𝒵`, by
`FurtherNotions.strictDescentIso`.

See more: oblomkov-rozansky-knot-homology-sheaves p.21; the descent of a complex to the quotient by `B`
See more: oblomkov-rozansky-knot-homology-sheaves p.14; differentials that commute with the group
See more: oblomkov-rozansky-knot-homology-sheaves p.47; the derived quotient by a copy of `B`
Convention: sheaves on `Hilb^free`, the stable triples modulo `B`, are `B`-equivariant modules on all triples up to quasi-isomorphism at the stable ones (`DerivedCategory`). So a complex equivariant up to corrections `∂` descends to an equivariant one: p.47's derived quotient of `B × 𝒵`, with `D + d_ce + ∂`. -/
def derivedDescent (n : ℕ) :
    LargeHomotopyCategory (freeTripleSpace n) (fun _ => 0) (split := false) ⥤ DerivedCategory n :=
  CategoryTheory.Quotient.lift _
    (borelQuotient (freeTripleSpace n) ⋙ equivariantSections n ⋙ (stableQuasiIsos n).Q)
    fun _ _ _ _ => map_borelQuotient_of_homotopic

end OblomkovRozansky
