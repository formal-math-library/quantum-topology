import Canon.Lemmas.Supergeometry.Fock.Wedge
import Canon.Lemmas.Supergeometry.Line.SpinFrames
import Canon.Lemmas.Supergeometry.Line.SpinTransport
import Canon.Supergeometry.EuclideanLine.Twist.FreeFermions

/-!
# Harmonic spinors and components

## Main definitions

* `Supermanifold.LineBordism.fockEquiv`: the Fock space of a bordism in terms of the components of
  the spin double cover.
-/

open TopologicalSpace Set Topology Module FurtherTheory

noncomputable section

namespace Supermanifold.LineBordism

open LineFamily

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {n : ℤ}
  {s : S.space}

variable (B n s) in
/-- The components of the spin double cover of `n` copies of a bordism over a parameter. -/
abbrev Pieces : Type := ((B.pieces s).copies n).pieces.Piece

variable (B s) in
/-- The frames of the core of a bordism over a parameter. -/
abbrev FibreFrame : Type :=
  {a : B.family.Frame B.core // B.family.proj a.point = s}

theorem _root_.Supermanifold.LineFamily.Frame.proj_toSpin {a : B.family.Frame B.core}
    (h : B.family.proj a.point = s) : B.family.proj a.toSpin.point = s :=
  (congrArg (fun y : B.core => B.family.proj y.1) a.point_toSpin).trans h

/-- The component of the spin double cover to which a frame belongs. -/
def toPiece (a : Fin n.natAbs × B.FibreFrame s) : B.Pieces n s :=
  ⟨a.1, (fibreComponent a.2.1.toSpin (Frame.proj_toSpin a.2.2) : B.family.SpinComponents B.core s)⟩

theorem surjective_toPiece :
    Function.Surjective (toPiece : Fin n.natAbs × B.FibreFrame s → B.Pieces n s) := by
  rintro ⟨i, x⟩
  obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq (x : B.family.SpinComponents B.core s)
  obtain ⟨a, rfl⟩ := Frame.surjective_toSpin b
  exact ⟨(i, ⟨a, (congrArg (fun y : B.core => B.family.proj y.1) a.point_toSpin).symm.trans hb⟩),
    rfl⟩

theorem toPiece_congr {i : Fin n.natAbs} {a b : B.FibreFrame s}
    (h : a.1.toSpin = b.1.toSpin) : toPiece (n := n) (i, a) = toPiece (i, b) :=
  congrArg (Sigma.mk i) (congrArg ConnectedComponents.mk (Subtype.ext h))

theorem toPiece_neg {i : Fin n.natAbs} {a b : B.FibreFrame s}
    (h : b.1.toSpin = -a.1.toSpin) : toPiece (n := n) (i, b) = -toPiece (i, a) :=
  congrArg (Sigma.mk i) (congrArg ConnectedComponents.mk (Subtype.ext h))

theorem _root_.IsLocallyConstant.of_exists_continuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Z} {g : Y → Z} (hg : IsLocallyConstant g)
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ F : U → Y, Continuous F ∧ ∀ y, f y.1 = g (F y)) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  obtain ⟨U, hU, hx, F, hF, e⟩ := h x
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩, Filter.eventually_map]
  filter_upwards [(hg.comp_continuous hF).eventually_eq ⟨x, hx⟩] with y hy
  exact (e y).trans (hy.trans (e ⟨x, hx⟩).symm)

theorem continuous_ofSpin_fibre (c : B.family.atlas) :
    Continuous fun b : {b : B.family.spinProj B.core ⁻¹' {s} // b.1.point.1 ∈ c.1.domain} =>
      (⟨Frame.ofSpin c b.1.1 b.2, b.1.2⟩ : {a : B.family.Frame B.core //
        B.family.proj a.point = s}) := by
  have h : Continuous fun b : {b : B.family.spinProj B.core ⁻¹' {s} // b.1.point.1 ∈ c.1.domain} =>
      (⟨b.1.1, b.2⟩ : {b : B.family.Spin B.core // b.point.1 ∈ c.1.domain}) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  exact Continuous.subtype_mk ((Frame.continuous_ofSpin c).comp h) _

/-- A harmonic spinor is a locally constant function on the spin double cover. -/
theorem exists_spinFunction (f : B.fibreSpinors n.natAbs s) (i : Fin n.natAbs) :
    ∃ g : B.family.spinProj B.core ⁻¹' {s} → ℝ, IsLocallyConstant g ∧
      ∀ a, g ⟨a.1.toSpin, Frame.proj_toSpin a.2⟩ = f.1 (i, a) := by
  have h (b : B.family.spinProj B.core ⁻¹' {s}) :
      ∃ a : B.FibreFrame s, a.1.toSpin = b.1 := by
    obtain ⟨b, hb⟩ := b
    obtain ⟨a, rfl⟩ := Frame.surjective_toSpin b
    exact ⟨⟨a, (congrArg (fun y : B.core => B.family.proj y.1) a.point_toSpin).symm.trans hb⟩, rfl⟩
  choose r hr using h
  have hf (a b) (h : a.1.toSpin = b.1.toSpin) : f.1 (i, b) = f.1 (i, a) :=
    (f.2.2 i a b).1 (Frame.isImage_id_iff.2 h)
  refine ⟨fun b => f.1 (i, r b), f.2.1.of_exists_continuous fun b₀ => ?_,
    fun a => hf _ _ (hr ⟨a.1.toSpin, _⟩).symm⟩
  obtain ⟨c, hc⟩ := b₀.1.exists_chart
  exact ⟨{b | b.1.point.1 ∈ c.1.domain}, c.1.domain.isOpen.preimage
    (continuous_subtype_val.comp (Spin.continuous_point.comp continuous_subtype_val)), hc,
    fun b => (i, ⟨Frame.ofSpin c b.1.1 b.2, b.1.2⟩), .prodMk continuous_const
      (continuous_ofSpin_fibre c), fun b => hf _ _ ((Frame.toSpin_ofSpin c _ _).trans (hr _).symm)⟩

theorem apply_eq_of_toPiece_eq (f : B.fibreSpinors n.natAbs s) {a b : Fin n.natAbs × B.FibreFrame s}
    (h : toPiece a = toPiece b) : f.1 a = f.1 b := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  obtain rfl : i = j := congrArg Sigma.fst h
  obtain ⟨g, hg, hgf⟩ := exists_spinFunction f i
  rw [← hgf, ← hgf]
  exact hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 (eq_of_heq (Sigma.mk.inj h).2)) mem_connectedComponent

theorem isLocallyConstant_toPiece :
    IsLocallyConstant (toPiece : Fin n.natAbs × B.FibreFrame s → B.Pieces n s) := by
  have : LocallyConnectedSpace (B.family.spinProj B.core ⁻¹' {s}) :=
    (Spin.isFibrewiseConnected B.isFibrewiseConnected).locallyConnectedSpace s
  let t (a : B.FibreFrame s) :
      B.family.spinProj B.core ⁻¹' {s} := ⟨a.1.toSpin, Frame.proj_toSpin a.2⟩
  have ht : Continuous t := .subtype_mk (Frame.continuous_toSpin.comp continuous_subtype_val) _
  refine (IsLocallyConstant.iff_exists_open _).2 fun a =>
    ⟨{a.1} ×ˢ (t ⁻¹' connectedComponent (t a.2)), (isOpen_discrete _).prod
      (isOpen_connectedComponent.preimage ht), ⟨rfl, mem_connectedComponent⟩, ?_⟩
  rintro ⟨i, b⟩ ⟨rfl, hb⟩
  exact congrArg (Sigma.mk a.1) (ConnectedComponents.coe_eq_coe'.2 hb)

/-- The harmonic spinor with given values on the components. -/
def ofDual : Dual ℝ (Fock.Chain (B.Pieces n s)) →ₗ[ℝ] B.fibreSpinors n.natAbs s where
  toFun u := ⟨fun a => u (.of (toPiece a)), isLocallyConstant_toPiece.comp (u <| .of ·),
    fun _ a _ => ⟨fun h => congrArg (fun x => u (.of x))
        (toPiece_congr (Frame.isImage_id_iff.1 h)).symm,
      fun h => (congrArg (fun x => u (.of x))
        (toPiece_neg ((congrArg Frame.toSpin h).trans a.1.toSpin_neg))).trans
          ((congrArg u (Fock.Chain.of_neg _)).trans (map_neg u _))⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

theorem bijective_ofDual : Function.Bijective (ofDual (B := B) (n := n) (s := s)) := by
  refine ⟨fun u v h => Fock.Chain.hom_ext fun x => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := surjective_toPiece x
    exact congrFun (congrArg Subtype.val h) a
  · choose r hr using surjective_toPiece (B := B) (n := n) (s := s)
    refine ⟨Fock.Chain.lift (fun x => f.1 (r x)) fun x => ?_, Subtype.ext (funext fun a => ?_)⟩
    · let b : B.FibreFrame s :=
        ⟨(-(r x).2.1.1, (r x).2.1.2), (r x).2.2⟩
      refine (apply_eq_of_toPiece_eq f (b := ((r x).1, b)) ?_).trans ((f.2.2 _ (r x).2 b).2 rfl)
      exact (hr _).trans ((congrArg Neg.neg (hr x)).symm.trans
        (toPiece_neg (b := b) (r x).2.1.toSpin_neg).symm)
    · exact (Fock.Chain.lift_of _ _ _).trans (apply_eq_of_toPiece_eq f (hr _))

/-- The harmonic spinors are the functionals on the odd chains of components. -/
def spinorEquiv : Dual ℝ (Fock.Chain (B.Pieces n s)) ≃ₗ[ℝ] B.fibreSpinors n.natAbs s :=
  .ofBijective ofDual bijective_ofDual

theorem spinorEquiv_apply (u : Dual ℝ (Fock.Chain (B.Pieces n s)))
    (a : Fin n.natAbs × B.FibreFrame s) : (spinorEquiv u).1 a = u (.of (toPiece a)) :=
  rfl

/-- The odd chains of components are the functionals on the harmonic spinors. -/
def chainEquiv : Fock.Chain (B.Pieces n s) ≃ₗ[ℝ] Dual ℝ (B.fibreSpinors n.natAbs s) :=
  (evalEquiv ℝ _).trans spinorEquiv.symm.dualMap

theorem chainEquiv_apply (c : Fock.Chain (B.Pieces n s)) (f : B.fibreSpinors n.natAbs s) :
    chainEquiv c f = spinorEquiv.symm f c :=
  rfl

theorem eval_comp_chainEquiv (u : Dual ℝ (Fock.Chain (B.Pieces n s))) :
    Dual.eval ℝ _ (spinorEquiv u) ∘ₗ chainEquiv.toLinearMap = u :=
  LinearMap.ext fun c => (chainEquiv_apply c _).trans
    (congrArg (fun v : Dual ℝ _ => v c) (spinorEquiv.symm_apply_apply u))

theorem mem_frontier_core_iff {x : B.core} :
    x.1 ∈ frontier B.core ↔ x ∈ range B.incoming.toFun ∪ range B.outgoing.toFun := by
  rw [frontier_core]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y.1, hy⟩, Subtype.ext h⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, B.core_subset_source y.2⟩, y.2, rfl⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y.1, hy⟩, Subtype.ext h⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, B.core_subset_target y.2⟩, y.2, rfl⟩

theorem mem_vanishing_iff_spin {u : Dual ℝ (Fock.Chain (B.Pieces n s))} :
    u ∈ Fock.vanishing ((B.pieces s).copies n).pieces.piece ↔
      ∀ (i : Fin n.natAbs) (b : B.family.Spin B.core) (hb : B.family.proj b.point = s),
        b.point ∈ range B.incoming.toFun ∪ range B.outgoing.toFun →
          u (.of ⟨i, (fibreComponent b hb : B.family.SpinComponents B.core s)⟩) = 0 := by
  constructor
  · rintro hu i a ha (⟨y, hy⟩ | ⟨y, hy⟩)
    · obtain ⟨b, rfl, rfl⟩ := Spin.exists_map_eq B.isIsometric_incoming hy.symm
      exact hu (.inl ⟨i, (fibreComponent b ((B.isIsometric_incoming.proj_toFun b.point).symm.trans
        ha) : Y₀.SpinComponents (range Y₀.incl) s)⟩)
    · obtain ⟨b, rfl, rfl⟩ := Spin.exists_map_eq B.isIsometric_outgoing hy.symm
      exact hu (.inr ⟨i, (fibreComponent b ((B.isIsometric_outgoing.proj_toFun b.point).symm.trans
        ha) : Y₁.SpinComponents (range Y₁.incl) s)⟩)
  · rintro hu (⟨i, x⟩ | ⟨i, x⟩)
    · obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq (x : Y₀.SpinComponents (range Y₀.incl) s)
      exact hu i (Spin.map B.isIsometric_incoming b)
        ((B.isIsometric_incoming.proj_toFun b.point).trans hb) (.inl ⟨b.point, rfl⟩)
    · obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq (x : Y₁.SpinComponents (range Y₁.incl) s)
      exact hu i (Spin.map B.isIsometric_outgoing b)
        ((B.isIsometric_outgoing.proj_toFun b.point).trans hb) (.inr ⟨b.point, rfl⟩)

/-- The harmonic spinors that vanish at the boundary of the core. -/
theorem mem_vanishing_iff {u : Dual ℝ (Fock.Chain (B.Pieces n s))} :
    u ∈ Fock.vanishing ((B.pieces s).copies n).pieces.piece ↔ ∀ i a, a.1.point.1 ∈
      frontier B.core → (spinorEquiv u).1 (i, a) = 0 := by
  rw [mem_vanishing_iff_spin]
  refine forall_congr' fun i => ⟨fun h a ha => h _ (Frame.proj_toSpin a.2) ?_,
    fun h b hb hb' => ?_⟩
  · rw [a.1.point_toSpin]
    exact mem_frontier_core_iff.1 ha
  · obtain ⟨a, rfl⟩ := Frame.surjective_toSpin b
    rw [a.point_toSpin] at hb'
    exact h ⟨a, (congrArg (fun y : B.core => B.family.proj y.1) a.point_toSpin).symm.trans hb⟩
      (mem_frontier_core_iff.2 hb')

/-- The exterior algebra on the odd chains of components. -/
def exteriorEquiv : ExteriorAlgebra ℝ (Fock.Chain (B.Pieces n s)) ≃ₐ[ℝ]
    ExteriorAlgebra ℝ (Dual ℝ (B.fibreSpinors n.natAbs s)) :=
  .ofAlgHom (ExteriorAlgebra.map chainEquiv.toLinearMap)
    (ExteriorAlgebra.map chainEquiv.symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.comp_symm, ExteriorAlgebra.map_id])
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp, ExteriorAlgebra.map_id])

theorem exteriorEquiv_contract (u : Dual ℝ (Fock.Chain (B.Pieces n s)))
    (z : ExteriorAlgebra ℝ (Fock.Chain (B.Pieces n s))) : exteriorEquiv (Fock.contract u z) =
      CliffordAlgebra.contractLeft (Dual.eval ℝ _ (spinorEquiv u)) (exteriorEquiv z) := by
  have h := Fock.map_contract chainEquiv.toLinearMap (Dual.eval ℝ _ (spinorEquiv u)) z
  rw [eval_comp_chainEquiv] at h
  exact h

variable (B n s) in
/-- The relations of the Fock space in terms of components. -/
abbrev relations : Submodule ℝ (ExteriorAlgebra ℝ (Fock.Chain (B.Pieces n s))) :=
  Fock.relations (Fock.functionals (Fock.vanishing ((B.pieces s).copies n).pieces.piece))

theorem exists_exteriorEquiv_eq {f : B.fibreSpinors n.natAbs s}
    (hf : ∀ i a, a.1.point.1 ∈ frontier B.core → f.1 (i, a) = 0)
    (z : ExteriorAlgebra ℝ (Dual ℝ (B.fibreSpinors n.natAbs s))) :
    ∃ x ∈ B.relations n s, exteriorEquiv x =
      CliffordAlgebra.contractLeft (Dual.eval ℝ _ f) z := by
  obtain ⟨u, rfl⟩ := spinorEquiv.surjective f
  obtain ⟨z, rfl⟩ := exteriorEquiv.surjective z
  exact ⟨_, (Submodule.Quotient.mk_eq_zero _).1 (Fock.mk_contract (mem_vanishing_iff.2 hf) z),
    exteriorEquiv_contract u z⟩

theorem map_relations :
    (B.relations n s).map exteriorEquiv.toLinearEquiv.toLinearMap = Submodule.span ℝ
        {x | ∃ f : B.fibreSpinors n.natAbs s, (∀ i a, a.1.point.1 ∈ frontier B.core →
          f.1 (i, a) = 0) ∧ ∃ z, CliffordAlgebra.contractLeft (Dual.eval ℝ _ f) z = x} := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Fock.relations_le ?_))
    (Submodule.span_le.2 ?_)
  · rintro _ ⟨u, hu, rfl⟩ z
    have h : Fock.op (LinearMap.inr ℝ _ _ u) z = -Fock.contract u z := Fock.op_zero_left u z
    rw [h]
    refine neg_mem (Submodule.subset_span ⟨spinorEquiv u, mem_vanishing_iff.1 hu,
      exteriorEquiv z, (exteriorEquiv_contract u z).symm⟩)
  · rintro _ ⟨f, hf, z, rfl⟩
    exact exists_exteriorEquiv_eq hf z

variable (B n s) in
/-- The Fock space of a bordism in terms of the components of the spin double cover. -/
def fockEquiv : B.Fock n s ≃ₗ[ℝ] B.FockSpace n.natAbs s :=
  Submodule.Quotient.equiv _ _ exteriorEquiv.toLinearEquiv map_relations

theorem fockEquiv_toSpace (z : ExteriorAlgebra ℝ (Fock.Chain (B.Pieces n s))) :
    B.fockEquiv n s (Fock.Pieces.toSpace _ z) = Submodule.Quotient.mk (exteriorEquiv z) :=
  rfl

namespace MovingFrame

variable {U : Opens S.space}

/-- The component of a moving frame. -/
def component (p : B.MovingFrame n.natAbs U) (s : U) : B.family.SpinComponents B.core s.1 :=
  fibreComponent (p.2.1 s).toSpin (Frame.proj_toSpin (p.2.2 s))

/-- The component of a moving frame, in its copy. -/
def piece (p : B.MovingFrame n.natAbs U) (s : U) : B.Pieces n s.1 :=
  ⟨p.1, p.component s⟩

/-- The product of the components of moving frames in the Fock space. -/
def wedge (L : List (B.MovingFrame n.natAbs U)) (s : U) : B.Fock n s.1 :=
  Fock.Pieces.toSpace _ (Fock.wedge (fun p => p.piece s) L)

theorem chainEquiv_piece (p : B.MovingFrame n.natAbs U) (s : U) :
    chainEquiv (.of (p.piece s)) = p.coeff s :=
  LinearMap.ext fun f => congrFun (congrArg Subtype.val (spinorEquiv.apply_symm_apply f))
    (p.1, ⟨p.2.1 s, p.2.2 s⟩)

theorem fockEquiv_wedge (L : List (B.MovingFrame n.natAbs U)) (s : U) :
    B.fockEquiv n s (wedge L s) = product L s := by
  refine (fockEquiv_toSpace _).trans (congrArg _ ((map_list_prod _ _).trans ?_))
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  exact (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (p.chainEquiv_piece s))

end MovingFrame

end Supermanifold.LineBordism

end
