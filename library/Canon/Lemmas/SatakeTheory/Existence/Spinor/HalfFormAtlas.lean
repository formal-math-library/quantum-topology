import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscCoordinate
import Canon.Lemmas.SatakeTheory.Existence.Spinor.HalfFormChart

/-!
# Half forms on the discs of a curve

A square root of the canonical bundle of a smooth projective curve is read on the discs around
moving points of the curve by finitely many charts.  A chart has a coordinate at the point and a
density, the square of a generator of the square root in this coordinate; on a disc in two charts
the generators differ by a unit, whose square compares the densities.

## Main definitions

* `SatakeTheory.HalfFormAtlas`: coordinates, densities and quotients of generators on the discs.

## Main results

* `SatakeTheory.nonempty_halfFormAtlas`: a square root of the canonical bundle has an atlas.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement LanglandsSpectral
open LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

/-- Charts of a curve on the discs around moving points, with coordinates, densities of the squares
of generators of a square root of the canonical bundle, and the quotients of these generators. -/
structure HalfFormAtlas {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] where
  /-- The charts. -/
  Chart : Type
  /-- The disc lies in the chart. -/
  mem : Chart → PuncturedDiscData X → Prop
  mem_of_hom {i : Chart} {D D' : PuncturedDiscData X} (f : D ⟶ D') : mem i D → mem i D'
  exists_mem (D : PuncturedDiscData X) (hD : D.punctured = ∅) (hone : D.points.card = 1)
    (p : Ideal D.algebra) [p.IsPrime] :
    ∃ i, ∃ g ∉ p, ∀ (D' : PuncturedDiscData X) (f : D ⟶ D'), IsUnit (f.map.hom g) → mem i D'
  /-- The coordinate of a chart at the point. -/
  coordinate (i : Chart) (D : PuncturedDiscData X) : (functionsFunctor.obj D : Type u)
  span_coordinate {i : Chart} {D : PuncturedDiscData X} (h : mem i D) (hD : D.punctured = ∅)
    (hone : D.points.card = 1) : graphsFunctionsIdeal D = Ideal.span {coordinate i D}
  map_coordinate {i : Chart} {D D' : PuncturedDiscData X} (f : D ⟶ D') (h : mem i D)
    (hone : D.points.card = 1) (hone' : D'.points.card = 1) :
    (functionsFunctor.map f).hom (coordinate i D) = coordinate i D'
  /-- The form `s²` in the coordinate, for the generator `s` of the half forms. -/
  density (i : Chart) (D : PuncturedDiscData X) : (functionsFunctor.obj D : Type u)ˣ
  map_density {i : Chart} {D D' : PuncturedDiscData X} (f : D ⟶ D') (h : mem i D) :
    (functionsFunctor.map f).hom (density i D) = density i D'
  /-- The quotient of two generators. -/
  change (i j : Chart) (D : PuncturedDiscData X) : (functionsFunctor.obj D : Type u)ˣ
  map_change {i j : Chart} {D D' : PuncturedDiscData X} (f : D ⟶ D') (hi : mem i D) (hj : mem j D) :
    (functionsFunctor.map f).hom (change i j D) = change i j D'
  change_self {i : Chart} {D : PuncturedDiscData X} (h : mem i D) : change i i D = 1
  change_mul {i j l : Chart} {D : PuncturedDiscData X} (hi : mem i D) (hj : mem j D)
    (hl : mem l D) : change i j D * change j l D = change i l D
  density_eq {i j : Chart} {D : PuncturedDiscData X} (hi : mem i D) (hj : mem j D)
    (hone : D.points.card = 1)
    (d : Derivation D.algebra (functionsFunctor.obj D : Type u) (functionsFunctor.obj D : Type u)) :
    density i D * d (coordinate i D) = change i j D ^ 2 * density j D * d (coordinate j D)

namespace HalfFormChart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {θ : CanonicalSquareRoot X.hom} (C C' C'' : HalfFormChart θ)
  {D D' : PuncturedDiscData X}

/-- The points of a disc lie in the chart. -/
def Mem (D : PuncturedDiscData X) : Prop :=
  ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ C.domain

variable {C C' C''}

/-- Smaller discs lie in the chart. -/
theorem Mem.of_hom (h : C.Mem D) (f : D ⟶ D') : C.Mem D' := fun q hq => by
  obtain ⟨p, hp, rfl⟩ := f.exists_eq q hq
  exact fun x _ => h p hp (trivial : (testHom f.map).left x ∈ (⊤ : Scheme.Opens _))

/-- A disc of one point lies in a chart near every prime of the parameters. -/
theorem exists_mem_of_isPrime {ι : Type*} {C : ι → HalfFormChart θ}
    (hC : ∀ x, ∃ i, x ∈ (C i).domain) (hone : D.points.card = 1) (p : Ideal D.algebra) [p.IsPrime] :
    ∃ i, ∃ g ∉ p, ∀ (D' : PuncturedDiscData X) (f : D ⟶ D'), IsUnit (f.map.hom g) →
      (C i).Mem D' := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hone
  let z : PrimeSpectrum D.algebra := ⟨p, inferInstance⟩
  obtain ⟨i, hi⟩ := hC (q.left z)
  obtain ⟨_, ⟨g, rfl⟩, hg, hgi⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show z ∈ q.left ⁻¹ᵁ (C i).domain from hi) (q.left ⁻¹ᵁ (C i).domain).2
  refine ⟨i, g, hg, fun D' f hu q' hq' x _ => ?_⟩
  obtain ⟨p', hp', rfl⟩ := f.exists_eq q' hq'
  obtain rfl := Finset.mem_singleton.1 (hq ▸ hp')
  exact hgi fun hx => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)

variable [IsAlgClosed k]

/-- The disc lies in the chart. -/
theorem Mem.le (h : C.Mem D) : ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ C.domain :=
  le_preimage_discCurvePoint h

open Classical in
variable (C D) in
/-- The coordinate of the chart less its values at the points. -/
def discCoordinate : (functionsFunctor.obj D : Type u) :=
  if h : C.Mem D then curveValue (discCurvePoint D) h.le C.coordinate -
    ∑ q : {q // q ∈ D.points}, D.baseHom (curveValue q.1 (h q.1 q.2) C.coordinate) else 0

/-- For one point it is the coordinate less its value at the point. -/
theorem discCoordinate_eq (h : C.Mem D) (hone : D.points.card = 1) {q : testScheme D.algebra ⟶ X}
    (hq : q ∈ D.points) : C.discCoordinate D = curveValue (discCurvePoint D) h.le C.coordinate -
      D.baseHom (curveValue q (h q hq) C.coordinate) := by
  have hs : Subsingleton {p // p ∈ D.points} :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_coe, hone])
  rw [discCoordinate, dif_pos h, Fintype.sum_subsingleton _ ⟨q, hq⟩]

/-- Coordinates restrict. -/
theorem map_discCoordinate (h : C.Mem D) (f : D ⟶ D') (hone : D.points.card = 1)
    (hone' : D'.points.card = 1) :
    (functionsFunctor.map f).hom (C.discCoordinate D) = C.discCoordinate D' := by
  obtain ⟨q', hq'⟩ := Finset.card_pos.1 (hone'.symm ▸ Nat.one_pos)
  obtain ⟨q, hq, rfl⟩ := f.exists_eq q' hq'
  rw [discCoordinate_eq h hone hq, discCoordinate_eq (h.of_hom f) hone' hq', map_sub,
    PuncturedDiscData.functionsFunctor_baseHom, map_curveValue (testHom_discCurvePoint f) h.le
      (h.of_hom f).le, map_curveValue rfl (h q hq) (h.of_hom f _ hq')]

open Classical in
variable (C D) in
/-- The square of the generator in the coordinate, on the disc. -/
def discDensity : (functionsFunctor.obj D : Type u)ˣ :=
  if h : C.Mem D then Units.map (curveValue (discCurvePoint D) h.le).toMonoidHom C.density else 1

theorem val_discDensity (h : C.Mem D) :
    (C.discDensity D : (functionsFunctor.obj D : Type u)) =
      curveValue (discCurvePoint D) h.le (C.density : Γ(X.left, C.domain)) := by
  rw [discDensity, dif_pos h]
  rfl

/-- It restricts. -/
theorem map_discDensity (h : C.Mem D) (f : D ⟶ D') :
    (functionsFunctor.map f).hom (C.discDensity D) = C.discDensity D' := by
  rw [val_discDensity h, val_discDensity (h.of_hom f),
    map_curveValue (testHom_discCurvePoint f) h.le (h.of_hom f).le]

theorem Mem.le_inf (h : C.Mem D) (h' : C'.Mem D) :
    ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ (C.domain ⊓ C'.domain) := fun _ hx => ⟨h.le hx, h'.le hx⟩

open Classical in
variable (C C' D) in
/-- The quotient of the generators, on the disc. -/
def discChange : (functionsFunctor.obj D : Type u)ˣ :=
  if h : C.Mem D ∧ C'.Mem D then
    Units.map (curveValue (discCurvePoint D) (h.1.le_inf h.2)).toMonoidHom (C.change C') else 1

theorem val_discChange (h : C.Mem D) (h' : C'.Mem D) :
    (C.discChange C' D : (functionsFunctor.obj D : Type u)) =
      curveValue (discCurvePoint D) (h.le_inf h')
        (C.change C' : Γ(X.left, C.domain ⊓ C'.domain)) := by
  rw [discChange, dif_pos ⟨h, h'⟩]
  rfl

/-- It restricts. -/
theorem map_discChange (h : C.Mem D) (h' : C'.Mem D) (f : D ⟶ D') :
    (functionsFunctor.map f).hom (C.discChange C' D) = C.discChange C' D' := by
  rw [val_discChange h h', val_discChange (h.of_hom f) (h'.of_hom f),
    map_curveValue (testHom_discCurvePoint f) (h.le_inf h') ((h.of_hom f).le_inf (h'.of_hom f))]

/-- It is multiplicative. -/
theorem discChange_mul (h : C.Mem D) (h' : C'.Mem D) (h'' : C''.Mem D) :
    C.discChange C' D * C'.discChange C'' D = C.discChange C'' D := by
  let W := C.domain ⊓ C'.domain ⊓ C''.domain
  have hW : ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ W := fun _ hx => ⟨h.le_inf h' hx, h''.le hx⟩
  have h₁ : W ≤ C.domain ⊓ C'.domain := inf_le_left
  have h₂ : W ≤ C'.domain ⊓ C''.domain := inf_le_inf_right _ inf_le_right
  have h₃ : W ≤ C.domain ⊓ C''.domain := inf_le_inf_right _ inf_le_left
  refine Units.ext ?_
  rw [Units.val_mul, val_discChange h h', val_discChange h' h'', val_discChange h h'',
    ← curveValue_res _ hW h₁, ← curveValue_res _ hW h₂, ← curveValue_res _ hW h₃, ← map_mul,
    C.change_mul C' C'' h₁ h₂ h₃]

/-- **The squares of the generators of two charts in their coordinates, on a disc.** -/
theorem discDensity_eq (h : C.Mem D) (h' : C'.Mem D) (hone : D.points.card = 1)
    (d : Derivation D.algebra (functionsFunctor.obj D : Type u) (functionsFunctor.obj D : Type u)) :
    C.discDensity D * d (C.discCoordinate D) =
      C.discChange C' D ^ 2 * C'.discDensity D * d (C'.discCoordinate D) := by
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
  have : X.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from X.hom]; infer_instance⟩
  let ρ := curveValue (discCurvePoint D) (h.le_inf h')
  let _ : Module Γ(X.left, C.domain ⊓ C'.domain) (functionsFunctor.obj D : Type u) :=
    Module.compHom _ ρ
  let d' : Γ(X.left, C.domain ⊓ C'.domain) →+ (functionsFunctor.obj D : Type u) :=
    d.toLinearMap.toAddMonoidHom.comp ρ.toAddMonoidHom
  have key := C.density_smul_eq C' (C.isAffineOpen.inf C'.isAffineOpen) le_rfl (d := d')
    (fun a b => ?_) fun c => ?_
  · have hd : ∀ {E : HalfFormChart θ} (hE : E.Mem D), d (E.discCoordinate D) =
        d (curveValue (discCurvePoint D) hE.le E.coordinate) := fun hE => by
      rw [discCoordinate_eq hE hone hq, map_sub]
      exact (congrArg (_ - ·) (d.map_algebraMap _)).trans (sub_zero _)
    have hc : curveValue (discCurvePoint D) (h.le_inf h') (X.left.presheaf.map (homOfLE le_rfl).op
        (C.change C' : Γ(X.left, C.domain ⊓ C'.domain))) = C.discChange C' D :=
      (curveValue_res _ (h.le_inf h') le_rfl _).trans (val_discChange h h').symm
    change ρ _ * d (ρ _) = ρ _ * d (ρ _) at key
    rw [map_mul, map_pow, hc, curveValue_res, curveValue_res, curveValue_res, curveValue_res] at key
    rw [hd h, hd h', val_discDensity h, val_discDensity h']
    exact key
  · exact (congrArg d (map_mul ρ a b)).trans (d.leibniz _ _)
  · exact (congrArg d ((curveValue_constants _ (h.le_inf h') c).trans
      (baseHom_algebraMap c).symm)).trans (d.map_algebraMap _)

end HalfFormChart

/-- **A square root of the canonical bundle has an atlas.** -/
theorem nonempty_halfFormAtlas {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (θ : CanonicalSquareRoot X.hom) : Nonempty (HalfFormAtlas X) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose C hC using HalfFormChart.exists_mem θ
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => ((C x).domain : Set X.left))
    fun x => (C x).domain.isOpen.mem_nhds (hC x)
  let E : Fin s.card → HalfFormChart θ := fun i => C (s.equivFin.symm i)
  have hE : ∀ x, ∃ i, x ∈ (E i).domain := fun x => by
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ x))
    exact ⟨s.equivFin ⟨y, hy⟩, by simpa [E] using hx⟩
  exact ⟨{
    Chart := Fin s.card
    mem i := (E i).Mem
    mem_of_hom f h := h.of_hom f
    exists_mem D _ hone p _ := HalfFormChart.exists_mem_of_isPrime hE hone p
    coordinate i D := (E i).discCoordinate D
    span_coordinate {i D} h hD hone := by
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
      rw [HalfFormChart.discCoordinate_eq h hone hq]
      exact graphsFunctionsIdeal_eq_span_coordinate hD hone hq (E i).isAffineOpen (h q hq) h.le
        (E i).isCoordinate
    map_coordinate f h := HalfFormChart.map_discCoordinate h f
    density i D := (E i).discDensity D
    map_density f h := HalfFormChart.map_discDensity h f
    change i j D := (E i).discChange (E j) D
    map_change f hi hj := HalfFormChart.map_discChange hi hj f
    change_self h := mul_eq_left.1 (HalfFormChart.discChange_mul h h h)
    change_mul := HalfFormChart.discChange_mul
    density_eq := HalfFormChart.discDensity_eq }⟩

end SatakeTheory
