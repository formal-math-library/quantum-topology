import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum
import Canon.Lemmas.Spectrum.SmashWithSpaceFunction
import Canon.Lemmas.Topology.SmashClass

/-!
# Iterated smash products and the smash product with the sphere spectrum

For compact Hausdorff based spaces `X` and `Y` the smash product `(E ∧ X) ∧ Y` is a smash product
`E ∧ (X ∧ Y)`, and for a locally compact based space `X` the smash product `S ∧ X` with the sphere
spectrum is the suspension spectrum `Σ^∞ X`.

## Main results

* `CoordinateFree.SmashWithSpace.assoc`: `(E ∧ X) ∧ Y = E ∧ (X ∧ Y)`.
* `CoordinateFree.SmashWithSpace.suspension`: `S ∧ X = Σ^∞ X`.
-/

universe u v w

open CategoryTheory OnePoint Topology

noncomputable section

/-- The quotient map `X × Y → X ∧ Y` is proper for compact `T₁` spaces. -/
theorem SmashProduct.isProperMap_mk {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T1Space X] [T1Space Y] (x₀ : X)
    (y₀ : Y) : IsProperMap fun p : X × Y => SmashProduct.mk x₀ y₀ p.1 p.2 := by
  let π : X × Y → SmashProduct x₀ y₀ := fun p => SmashProduct.mk x₀ y₀ p.1 p.2
  let w : Set (X × Y) := {p | p.1 = x₀ ∨ p.2 = y₀}
  have hw : IsClosed w :=
    (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)
  have hπ : ∀ p ∉ w, ∀ p', π p = π p' → p = p' := fun p hp p' h =>
    Prod.ext_iff.2 ((mk_eq_mk_iff (fun h => hp (.inl h)) fun h => hp (.inr h)).1 h)
  have hsat : ∀ C : Set (X × Y), IsClosed C → IsClosed (π ⁻¹' (π '' C)) := by
    intro C hC
    by_cases h : ∃ p ∈ C, p ∈ w
    · obtain ⟨p₁, hp₁, hw₁⟩ := h
      convert hC.union hw using 1
      refine Set.Subset.antisymm ?_ (Set.union_subset (Set.subset_preimage_image π C) fun p hp =>
        ⟨p₁, hp₁, Quot.sound ⟨hw₁, hp⟩⟩)
      rintro p ⟨p', hp', h⟩
      by_cases hp : p ∈ w
      · exact .inr hp
      · exact .inl (hπ p hp p' h.symm ▸ hp')
    · push Not at h
      convert hC using 1
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image π C)
      rintro p ⟨p', hp', h'⟩
      exact hπ p' (h p' hp') p h' ▸ hp'
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_quot_mk, fun C hC => ?_,
    fun q => ?_⟩
  · exact isQuotientMap_quot_mk.isClosed_preimage.1 (hsat C hC)
  · induction q using Quot.ind with
    | mk p => exact (Set.image_singleton ▸ hsat {p} isClosed_singleton).isCompact

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

section Assoc

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
  [T2Space X] [T2Space Y] {x₀ : X} {y₀ : Y}

/-- The pairing `(e, x ∧ y) ↦ (e ∧ x) ∧ y` of two pairings. -/
def SpacePairingHom.assoc {E F G : Prespectrum.{u, w} A} (g : SpacePairingHom E x₀ F)
    (k : SpacePairingHom F y₀ G) : SpacePairingHom E (SmashProduct.base x₀ y₀) G where
  map V := ⟨fun p => Quot.lift (fun q => k.map V (g.map V (p.1, q.1), q.2)) (fun q q' h => by
      have key : ∀ r : X × Y, r.1 = x₀ ∨ r.2 = y₀ →
          k.map V (g.map V (p.1, r.1), r.2) = G.base V := by
        rintro ⟨x, y⟩ (rfl | rfl)
        · exact (congrArg (fun e => k.map V (e, y)) (g.map_base_right V p.1)).trans
            (k.map_base_left V y)
        · exact k.map_base_right V _
      rw [key q h.1, key q' h.2]) p.2,
    by
      have hq := (isProperMap_id (X := E.space V)).prodMap (SmashProduct.isProperMap_mk x₀ y₀)
      refine (hq.isClosedMap.isQuotientMap hq.continuous
        (Function.surjective_id.prodMap Quot.mk_surjective)).continuous_iff.2 ?_
      exact (k.map V).continuous.comp (((g.map V).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  map_base_left V q := by
    induction q using Quot.ind with
    | mk q =>
      exact (congrArg (fun e => k.map V (e, q.2)) (g.map_base_left V q.1)).trans
        (k.map_base_left V q.2)
  map_base_right V e := k.map_base_right V (g.map V (e, x₀))
  map_structureMap V W h p q := by
    induction q using Quot.ind with
    | mk q =>
      exact (congrArg (fun e => k.map W (e, q.2)) (g.map_structureMap V W h p q.1)).trans
        (k.map_structureMap V W h _ q.2)

/-- The pairing `(e, x) ↦ (y ↦ g(e, x ∧ y))` into the function spectrum. -/
def SpacePairingHom.toFunction {E Z : Prespectrum.{u, w} A}
    (g : SpacePairingHom E (SmashProduct.base x₀ y₀) Z) :
    SpacePairingHom E x₀ (Z.function y₀) where
  map V :=
    let c : C((E.space V × X) × Y, Z.space V) := (g.map V).comp
      ⟨fun p => (p.1.1, SmashProduct.mk x₀ y₀ p.1.2 p.2),
        (continuous_fst.comp continuous_fst).prodMk (continuous_quot_mk.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
    have hc : ∀ p, c.curry p y₀ = Z.base V := fun p =>
      (congrArg (fun q => g.map V (p.1, q)) (Quot.sound ⟨.inr rfl, .inl rfl⟩)).trans
        (g.map_base_right V p.1)
    ⟨fun p => ⟨c.curry p, hc p⟩, c.curry.continuous.subtype_mk hc⟩
  map_base_left V _ := Subtype.ext (ContinuousMap.ext fun _ => g.map_base_left V _)
  map_base_right V e := Subtype.ext (ContinuousMap.ext fun _ =>
    (congrArg (fun q => g.map V (e, q)) (Quot.sound ⟨.inl rfl, .inl rfl⟩)).trans
      (g.map_base_right V e))
  map_structureMap V W h p _ :=
    Subtype.ext (ContinuousMap.ext fun _ => g.map_structureMap V W h p _)

/-- `(E ∧ X) ∧ Y` is `E ∧ (X ∧ Y)`, with `(e ∧ x) ∧ y` as the point `e ∧ (x ∧ y)`. -/
def SmashWithSpace.assoc {E : Spectrum.{u, w} A} (P : SmashWithSpace E x₀)
    (Q : SmashWithSpace P.spectrum y₀) : SmashWithSpace E (SmashProduct.base x₀ y₀) where
  spectrum := Q.spectrum
  unit := P.unit.assoc Q.unit
  universal Z g := by
    let k : P.spectrum ⟶ Z.spaceFunction y₀ := (P.homEquiv (Z.spaceFunction y₀)).symm g.toFunction
    refine ⟨(Q.homEquiv Z).symm (SpacePairingHom.equivFunction.symm k.hom), fun V => ?_,
      fun f hf => ?_⟩
    · refine ContinuousMap.ext fun p => ?_
      obtain ⟨e, q⟩ := p
      induction q using Quot.ind with
      | mk q =>
        refine (Q.homEquiv_symm_unit _ V _ q.2).trans ?_
        exact congrArg (fun φ : ContinuousMap.BasedMap y₀ (Z.obj.base V) => φ.1 q.2)
          (P.homEquiv_symm_unit (Y := Z.spaceFunction y₀) g.toFunction V e q.1)
    · have hk : ObjectProperty.homMk (SpacePairingHom.equivFunction (Q.homEquiv Z f)) = k :=
        P.hom_ext (Y := Z.spaceFunction y₀) fun V e x =>
          Subtype.ext (ContinuousMap.ext fun y => by
            refine (DFunLike.congr_fun (hf V) (e, SmashProduct.mk x₀ y₀ x y)).trans ?_
            exact congrArg (fun φ : ContinuousMap.BasedMap y₀ (Z.obj.base V) => φ.1 y)
              (P.homEquiv_symm_unit (Y := Z.spaceFunction y₀) g.toFunction V e x).symm)
      exact (Q.homEquiv Z).eq_symm_apply.2 (SpacePairingHom.equivFunction.eq_symm_apply.2
        (congrArg (fun k => k.hom) hk))

end Assoc

section Suspension

attribute [local instance] FoundationalLemmas.SphereLSpectrum.discreteTopology_sphereZero

variable {X : Type w} [TopologicalSpace X] [LocallyCompactSpace X] {x₀ : X}

/-- The suspension map `(v, pt) ↦ (x ↦ g(v, x))` of `S⁰` into the function spectrum. -/
def SuspensionHom.toFunction {Z : Prespectrum.{u, w} A} (g : SuspensionHom x₀ Z) :
    SuspensionHom (∞ : Sphere 0) (Z.function x₀) where
  map V :=
    ⟨fun p => p.2.elim ((Z.function x₀).base V) fun _ => ⟨(g.map V).curry p.1, g.map_base V p.1⟩,
      continuous_prod_of_discrete_right.2 fun s => by
        induction s using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ => exact (g.map V).curry.continuous.subtype_mk _⟩
  map_infty V s := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe _ => exact Subtype.ext (ContinuousMap.ext fun x => g.map_infty V x)
  map_base _ _ := rfl
  map_structureMap V W h v a s := by
    induction s using OnePoint.rec with
    | infty => exact ((Z.function x₀).structureMap_base V W h _).symm
    | coe _ => exact Subtype.ext (ContinuousMap.ext fun x => g.map_structureMap V W h v a x)

/-- `S ∧ X` is `Σ^∞ X`, with `v ∧ x` as the point `v ∧ x`. -/
def SmashWithSpace.suspension (S : SuspensionSpectrum.{u, 0, w} A (∞ : Sphere 0))
    (P : SmashWithSpace S.spectrum x₀) : SuspensionSpectrum.{u, w, w} A x₀ where
  spectrum := P.spectrum
  unit :=
    { map := fun V => (P.unit.map V).comp
        (((S.unit.map V).comp ⟨fun v => (v, OnePoint.some 0), by fun_prop⟩).prodMap (.id X))
      map_infty := fun V x =>
        (congrArg (fun e => P.unit.map V (e, x)) (S.unit.map_infty V _)).trans
          (P.unit.map_base_left V x)
      map_base := fun V v => P.unit.map_base_right V _
      map_structureMap := fun V W h v a x =>
        (congrArg (fun e => P.unit.map W (e, x)) (S.unit.map_structureMap V W h v a _)).trans
          (P.unit.map_structureMap V W h _ x) }
  universal Z g := by
    obtain ⟨k, hk, hk'⟩ := S.universal (Z.spaceFunction x₀) g.toFunction
    refine ⟨(P.homEquiv Z).symm (SpacePairingHom.equivFunction.symm k.hom), fun V => ?_,
      fun f hf => ?_⟩
    · refine ContinuousMap.ext fun p => ?_
      refine (P.homEquiv_symm_unit _ V _ p.2).trans ?_
      exact congrArg (fun φ : ContinuousMap.BasedMap x₀ (Z.obj.base V) => φ.1 p.2)
        (DFunLike.congr_fun (hk V) (p.1, OnePoint.some 0))
    · have hf' : ObjectProperty.homMk (SpacePairingHom.equivFunction (P.homEquiv Z f)) = k := by
        refine hk' _ fun V => ContinuousMap.ext fun q => ?_
        obtain ⟨v, s⟩ := q
        induction s using OnePoint.rec with
        | infty =>
          exact (congrArg ((SpacePairingHom.equivFunction (P.homEquiv Z f)).map V)
            (S.unit.map_base V v)).trans
              ((SpacePairingHom.equivFunction (P.homEquiv Z f)).map_base V)
        | coe s =>
          rw [FoundationalLemmas.SphereLSpectrum.coe_eq_one s]
          exact Subtype.ext (ContinuousMap.ext fun x => DFunLike.congr_fun (hf V) (v, x))
      exact (P.homEquiv Z).eq_symm_apply.2 (SpacePairingHom.equivFunction.eq_symm_apply.2
        (congrArg (fun k => k.hom) hf'))

open scoped Classical in
/-- The suspension map of `S⁰` into the cofree spectrum that marks the vector `u`. -/
def markHom (A : IndexingSet U) (u : U) :
    SuspensionHom (∞ : Sphere 0) (Models.cofreeSpectrum A).obj where
  map V := ⟨fun p c => p.1.elim false fun v => p.2.elim false fun _ => decide (v.1 + c.1 = u),
    continuous_top⟩
  map_infty _ _ := rfl
  map_base V v := funext fun c => by induction v using OnePoint.rec <;> rfl
  map_structureMap V W h v a s := funext fun c => by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe s => exact congrArg (fun z => decide (z = u)) (add_assoc v.1 a.1 c.1)

end Suspension

open scoped Classical in
/-- The points `v ∧ x` of `S ∧ X`, for `v` in the sphere `S^V` and `x` in any based space `X`, are
identified exactly as in the smash product `S^V ∧ X` of spaces. -/
theorem SmashWithSpace.sphere_unit_eq_iff {S : SuspensionSpectrum.{u, 0, u} A (∞ : Sphere 0)}
    {X : Type u} [TopologicalSpace X] {x₀ : X} (P : SmashWithSpace S.spectrum x₀) {V : A}
    {v v' : OnePoint ↥V.1} {x x' : X} :
    P.unit.map V (S.unit.map V (v, OnePoint.some 0), x) =
        P.unit.map V (S.unit.map V (v', OnePoint.some 0), x') ↔
      SmashProduct.mk (∞ : OnePoint ↥V.1) x₀ v x = SmashProduct.mk ∞ x₀ v' x' := by
  have hbase : ∀ (v : OnePoint ↥V.1) (x : X), v = ∞ ∨ x = x₀ →
      P.unit.map V (S.unit.map V (v, OnePoint.some 0), x) = P.spectrum.obj.base V := by
    rintro v x (rfl | rfl)
    · exact (congrArg (fun e => P.unit.map V (e, x)) (S.unit.map_infty V _)).trans
        (P.unit.map_base_left V x)
    · exact P.unit.map_base_right V _
  have key : ∀ (v v' : OnePoint ↥V.1) (x x' : X), v ≠ ∞ → x ≠ x₀ →
      P.unit.map V (S.unit.map V (v, OnePoint.some 0), x) =
        P.unit.map V (S.unit.map V (v', OnePoint.some 0), x') → v = v' ∧ x = x' := by
    intro v v' x x' hv hx h
    induction v using OnePoint.rec with
    | infty => exact absurd rfl hv
    | coe v =>
      obtain ⟨θ, hθ, -⟩ := S.universal (Models.cofreeSpectrum A) (markHom A v.1)
      let κ : SpacePairingHom S.spectrum.obj x₀ (Models.cofreeSpectrum A).obj :=
        { map := fun W => ⟨fun p => if p.2 = x then θ.hom.map W p.1 else
            (Models.cofreeSpectrum A).obj.base W, continuous_top⟩
          map_base_left := fun W y => by
            show (if y = x then _ else _) = _
            split_ifs
            · exact θ.hom.map_base W
            · rfl
          map_base_right := fun W e => if_neg (Ne.symm hx)
          map_structureMap := fun W W' h p y => by
            show (if y = x then _ else _) =
              (Models.cofreeSpectrum A).obj.structureMap W W' h (if y = x then _ else _, p.2)
            split_ifs
            · exact θ.hom.map_structureMap W W' h p
            · exact ((Models.cofreeSpectrum A).obj.structureMap_base W W' h p.2).symm }
      have h₁ := congrArg (((P.homEquiv (Models.cofreeSpectrum A)).symm κ).hom.map V) h
      rw [P.homEquiv_symm_unit, P.homEquiv_symm_unit] at h₁
      have e : ∀ w, θ.hom.map V (S.unit.map V (w, OnePoint.some 0)) =
          (markHom A v.1).map V (w, OnePoint.some 0) := fun w =>
        DFunLike.congr_fun (hθ V) (w, OnePoint.some 0)
      have h₂ : (markHom A v.1).map V ((v : OnePoint ↥V.1), OnePoint.some 0) =
          if x' = x then (markHom A v.1).map V (v', OnePoint.some 0) else
            (Models.cofreeSpectrum A).obj.base V := by
        rw [← e, ← e]
        exact (if_pos rfl).symm.trans h₁
      have h₃ : (markHom A v.1).map V ((v : OnePoint ↥V.1), OnePoint.some 0) (0 : ↥V.1ᗮ) = true :=
        decide_eq_true (add_zero v.1)
      by_cases hx' : x' = x
      · replace h₃ := (congrFun (h₂.trans (if_pos hx')) (0 : ↥V.1ᗮ)).symm.trans h₃
        induction v' using OnePoint.rec with
        | infty => exact absurd h₃ Bool.false_ne_true
        | coe v' =>
          exact ⟨congrArg OnePoint.some (Subtype.ext ((of_decide_eq_true h₃).symm.trans
            (add_zero v'.1))), hx'.symm⟩
      · exact absurd ((congrFun (h₂.trans (if_neg hx')) (0 : ↥V.1ᗮ)).symm.trans h₃)
          Bool.false_ne_true
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hv : v = ∞ ∨ x = x₀
    · by_cases hv' : v' = ∞ ∨ x' = x₀
      · exact Quot.sound ⟨hv, hv'⟩
      · obtain ⟨rfl, rfl⟩ := key v' v x' x (fun h => hv' (.inl h)) (fun h => hv' (.inr h)) h.symm
        rfl
    · obtain ⟨rfl, rfl⟩ := key v v' x x' (fun h => hv (.inl h)) (fun h => hv (.inr h)) h
      rfl
  · by_cases hv : v = ∞ ∨ x = x₀
    · rw [hbase v x hv, hbase v' x' (SmashProduct.mk_eq_base_iff.1
        (h.symm.trans (SmashProduct.mk_eq_base_iff.2 hv)))]
    · obtain ⟨rfl, rfl⟩ := (SmashProduct.mk_eq_mk_iff (fun h => hv (.inl h))
        fun h => hv (.inr h)).1 h
      rfl

end CoordinateFree
