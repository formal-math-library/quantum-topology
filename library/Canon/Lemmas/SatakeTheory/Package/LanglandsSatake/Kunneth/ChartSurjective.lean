import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartPresentation
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.TransferSheaf
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.SurjectiveLocalization

/-!
# Divisibility over the inverse images of affine opens of the base

On a chart of a morphism with coordinates along the fibres, functions from the base commute with
the derivations along the fibres. Over the part above an affine open of the base the chart is
affine, and if each derivation is surjective on the common kernel of those before it in the
sections over the chart of a quasi-coherent D-module, the same holds there.

## Main results

* `LanglandsSatake.commute_mulOn_pullbackSections_ops`
* `LanglandsSatake.isAffineOpen_source_inf_preimage`
* `LanglandsSatake.surjectiveBelow_source_inf_preimage`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace SatakePackage

/-- A function killed by a derivation of a frame commutes with it. -/
theorem DifferentialFrame.commute_coeff_op {R D : Type*} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) {i : Fin n} {f : R} (h : Φ.der i f = 0) :
    Commute (Φ.coeff f) (Φ.op i) := by
  have := Φ.op_coeff i f
  rw [h, map_zero, add_zero] at this
  exact this.symm

end SatakePackage

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The values of a homomorphism out of a localisation commute with an element if those at the ring
that is localised do. -/
theorem commute_of_isLocalization {A B C R F : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] [CommRing C] [Ring R] (φ : C →+* R) [FunLike F B C]
    [RingHomClass F B C] (ψ : F) {r : R} (h : ∀ a, Commute (φ (ψ (algebraMap A B a))) r) (b : B) :
    Commute (φ (ψ b)) r := by
  obtain ⟨⟨a, m⟩, hab⟩ := IsLocalization.surj M b
  obtain ⟨u, hu⟩ := ((IsLocalization.map_units B m).map ψ).map φ
  rw [show φ (ψ b) = φ (ψ (algebraMap A B a)) * ↑u⁻¹ by
    rw [Units.eq_mul_inv_iff_mul_eq, hu, ← map_mul, ← map_mul, hab]]
  exact (h a).mul_left (Commute.units_inv_left (hu ▸ h m))

section

variable {X : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {V W : Opens X}

/-- Restrictions of commuting sections of a sheaf of rings commute. -/
theorem commute_of_resRing_eq {p q : S.obj.obj (op W)} (h : Commute p q) (hV : V ≤ W)
    {p' : S.obj.obj (op V)} (hp : resRing S hV p = p') : Commute p' (resRing S hV q) :=
  hp ▸ h.map (resRing S hV)

/-- Sections of a sheaf of rings commute if they do on a cover. -/
theorem commute_of_cover {ι : Type u} {T : ι → Opens X} (hT : ∀ i, T i ≤ W) (hW : W ≤ iSup T)
    {p q : S.obj.obj (op W)} {p' q' : ∀ i, S.obj.obj (op (T i))}
    (hp : ∀ i, resRing S (hT i) p = p' i) (hq : ∀ i, resRing S (hT i) q = q' i)
    (h : ∀ i, Commute (p' i) (q' i)) : Commute p q :=
  TopCat.Sheaf.eq_of_locally_eq' S T W (fun i => homOfLE (hT i)) hW _ _ fun i => by
    refine (map_mul (resRing S (hT i)) p q).trans (Eq.trans ?_
      (map_mul (resRing S (hT i)) q p).symm)
    rw [hp, hq, (h i).eq]

end

/-- Elements of a bundled ring commute if they do for its ring structure. -/
theorem commute_of_ring {R : RingCat.{u}} {x y : R} (h : letI := R.ring; Commute x y) :
    Commute x y :=
  h

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {d : ℕ} (c : FibreChart f d)

variable (f) in
/-- The transfer bimodule is a sheaf, presented on charts by the derivations along the fibres. -/
theorem exists_isPresentedBy_transferBimodule :
    ∃ hT : TopCat.Presheaf.IsSheaf (transferBimodule f).carrier.presheaf,
      ∀ {d : ℕ} (c : FibreChart f d), IsPresentedBy ((transferBimodule f).overInverseImage hT)
        (pullbackOperator f c.source) c.ops :=
  ⟨isSheaf_transferBimodule f, fun c => c.isPresentedBy⟩

omit [CharZero k] in
/-- A derivation along the fibres kills the functions of the base. -/
theorem deriv_natAdd_pullbackSections (l : Fin d) (b : Γ(Y.left, c.target)) :
    c.sourceCoord.deriv (Fin.natAdd c.dim l) (pullbackSections f c.source_le b) = 0 := by
  let := pullAlgebra f c.source_le
  have := pullAlgebra_isScalarTower f c.source_le
  refine Eq.trans ?_ (LinearMap.congr_fun (c.targetCoord.deriv_inr_comp_algebraMap
    Γ(X.left, c.source) (c.sourceCoord.reindex finSumFinEquiv.symm)
      (fun i => (CoordinateSystem.reindex_coord _ _ _).trans (c.coord_castAdd i)) l) b)
  rw [LinearMap.comp_apply]
  exact (Derivation.congr_fun (c.sourceCoord.deriv_reindex finSumFinEquiv.symm (.inr l))
    (pullbackSections f c.source_le b)).symm

/-- Functions from the base commute with the derivations along the fibres. -/
theorem commute_functionRingHom_ops (l : Fin d) (b : Γ(Y.left, c.target)) :
    Commute (functionRingHom X c.source (pullbackSections f c.source_le b)) (c.ops l) := by
  have h := (differentialFrameOn X c.isAffineOpen_source c.sourceCoord).commute_coeff_op
    (deriv_natAdd_pullbackSections c l b)
  rw [coe_differentialFrameOn_coeff] at h
  exact commute_of_ring (R := (differentialOperatorSheaf X).obj.obj (op c.source)) h

variable [IsSeparated Y.hom]

omit [CharZero k] in
/-- An affine open of the base inside the target is covered by basic opens of the target, whose
functions generate the unit ideal on it. -/
theorem exists_basicOpen_cover_target {V : Y.left.Opens} (hV : IsAffineOpen V) :
    ∃ s : Set Γ(Y.left, c.target), (∀ g ∈ s, Y.left.basicOpen g ≤ V) ∧
      Ideal.span ((restrictSections Y (inf_le_right : V ⊓ c.target ≤ c.target)) '' s) = ⊤ := by
  have : Y.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from Y.hom]; infer_instance⟩
  have hVT : IsAffineOpen (V ⊓ c.target) := hV.inf c.isAffineOpen_target
  refine ⟨{g | Y.left.basicOpen g ≤ V}, fun g hg => hg, hVT.iSup_basicOpen_eq_self_iff.1 ?_⟩
  refine le_antisymm (iSup_le fun g => Y.left.basicOpen_le g.1) fun y hy => ?_
  obtain ⟨g, hg, hyg⟩ := c.isAffineOpen_target.exists_basicOpen_le ⟨y, hy.1⟩ hy.2
  refine Opens.mem_iSup.2 ⟨⟨_, g, hg, rfl⟩, ?_⟩
  exact (Y.left.basicOpen_res g (homOfLE inf_le_right).op).ge ⟨hy, hyg⟩

omit [CharZero k] in
/-- The part of the chart over an affine open of the base is affine. -/
theorem isAffineOpen_source_inf_preimage {V : Y.left.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (c.source ⊓ f.left ⁻¹ᵁ V) := by
  obtain ⟨s, hs, hspan⟩ := exists_basicOpen_cover_target c hV
  have hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target) := fun x hx =>
    ⟨hx.2, c.source_le hx.1⟩
  let φ := pullbackSections f hle
  let r := restrictSections Y (inf_le_right : V ⊓ c.target ≤ c.target)
  refine isAffineOpen_of_isAffineOpen_basicOpen _ (φ '' (r '' s)) ?_ ?_
  · change Ideal.span (φ.toRingHom '' (r '' s)) = ⊤
    rw [← Ideal.map_span, hspan, Ideal.map_top]
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have e : φ (r g) = restrictSections X inf_le_left (pullbackSections f c.source_le g) :=
      (pullbackSections_restrict f hle inf_le_right g).symm.trans
        (restrict_pullbackSections f c.source_le inf_le_left g).symm
    rw [e, show X.left.basicOpen (restrictSections X inf_le_left
        (pullbackSections f c.source_le g)) = X.left.basicOpen (pullbackSections f c.source_le g)
      from ?_]
    · exact c.isAffineOpen_source.basicOpen _
    refine (X.left.basicOpen_res _ (homOfLE inf_le_left).op).trans (inf_eq_right.2 ?_)
    refine (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g).trans_le ?_
    exact le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono (hs g hg)))

/-- On the part of the chart over an affine open of the base, all functions from that open commute
with the derivations along the fibres. -/
theorem commute_functionRingHom_ops_res {V : Y.left.Opens} (hV : IsAffineOpen V)
    (hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target))
    (b : Γ(Y.left, V ⊓ c.target)) (l : Fin d) :
    Commute (functionRingHom X (c.source ⊓ f.left ⁻¹ᵁ V) (pullbackSections f hle b))
      (resElts (differentialOperatorSheaf X) c.ops inf_le_left l) := by
  obtain ⟨s, hs, hspan⟩ := exists_basicOpen_cover_target c hV
  have : Y.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from Y.hom]; infer_instance⟩
  have hVT : IsAffineOpen (V ⊓ c.target) := hV.inf c.isAffineOpen_target
  let T (g : s) := X.left.basicOpen (pullbackSections f c.source_le g.1)
  have hTD : ∀ g : s, T g ≤ c.source := fun g => X.left.basicOpen_le _
  have hTV : ∀ g : s, T g ≤ f.left ⁻¹ᵁ Y.left.basicOpen g.1 := fun g =>
    (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g.1).trans_le inf_le_right
  have hT : ∀ g : s, T g ≤ c.source ⊓ f.left ⁻¹ᵁ V := fun g =>
    le_inf (hTD g) ((hTV g).trans (f.left.preimage_mono (hs g g.2)))
  refine commute_of_cover (T := T) hT (fun x hx => ?_)
    (fun g => (resRing_functionRingHom _ _).trans (congrArg _
      ((restrict_pullbackSections f hle (hT g) b).trans (pullbackSections_restrict f (hTV g)
        (le_inf (hs g g.2) (Y.left.basicOpen_le g.1)) b))))
    (fun g => resRing_resRing _ _ _ (c.ops l)) fun g => ?_
  · have h : f.left x ∈ ⨆ a : (restrictSections Y inf_le_right '' s : Set Γ(Y.left, V ⊓ c.target)),
        Y.left.basicOpen a.1 := (hVT.iSup_basicOpen_eq_self_iff.2 hspan).ge (hle hx)
    obtain ⟨⟨_, g, hg, rfl⟩, hxg⟩ := Opens.mem_iSup.1 h
    refine Opens.mem_iSup.2 ⟨⟨g, hg⟩,
      (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g).ge ⟨hx.1, ?_⟩⟩
    exact ((Y.left.basicOpen_res g (homOfLE inf_le_right).op).le hxg).2
  · let := restrictionAlgebra Y (Y.left.basicOpen_le g.1)
    have : IsLocalization (Submonoid.powers g.1) Γ(Y.left, Y.left.basicOpen g.1) :=
      c.isAffineOpen_target.isLocalization_basicOpen g.1
    exact commute_of_isLocalization (Submonoid.powers g.1) (functionRingHom X (T g))
      (pullbackSections f (hTV g)) (fun a => commute_of_resRing_eq
        (commute_functionRingHom_ops c l a) (hTD g) ((resRing_functionRingHom _ _).trans (congrArg _
          ((restrict_pullbackSections f c.source_le (hTD g) a).trans
            (pullbackSections_restrict f (hTV g) (Y.left.basicOpen_le g.1) a))))) _

/-- **Divisibility over the inverse image of an affine open of the base.** -/
theorem surjectiveBelow_source_inf_preimage
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    {V : Y.left.Opens} (hV : IsAffineOpen V) (h : SurjectiveBelow c.ops (M.val.obj (op c.source))) :
    SurjectiveBelow (resElts (differentialOperatorSheaf X) c.ops
        (inf_le_left : c.source ⊓ f.left ⁻¹ᵁ V ≤ c.source))
      (M.val.obj (op (c.source ⊓ f.left ⁻¹ᵁ V))) := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  obtain ⟨s, hs, hspan⟩ := exists_basicOpen_cover_target c hV
  have hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target) := fun x hx =>
    ⟨hx.2, c.source_le hx.1⟩
  let r := restrictSections Y (inf_le_right : V ⊓ c.target ≤ c.target)
  have he : ∀ g, restrictSections X inf_le_left (pullbackSections f c.source_le g) =
      pullbackSections f hle (r g) := fun g => (restrict_pullbackSections f c.source_le
    inf_le_left g).trans (pullbackSections_restrict f hle inf_le_right g)
  have hG : ∀ g : s, X.left.basicOpen (pullbackSections f c.source_le g.1) ≤
      c.source ⊓ f.left ⁻¹ᵁ V := fun g =>
    (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g.1).trans_le
      (le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono (hs g g.2))))
  refine surjectiveBelow_of_isInvertedOn inf_le_left (functionRingHom X _) (pullbackSections f hle)
    (commute_functionRingHom_ops_res c hV hle)
    (fun g : s => functionRingHom X c.source (pullbackSections f c.source_le g.1)) (fun g => r g)
    (fun g => (resRing_functionRingHom _ _).trans (congrArg _ (he g))) hG
    (fun g => isInvertedOn_functionRingHom
      (Scheme.Modules.isLocalizingOn_of_isAffineOpen c.isAffineOpen_source) rfl _)
    (fun g => isInvertedOn_functionRingHom (Scheme.Modules.isLocalizingOn_of_isAffineOpen
      (isAffineOpen_source_inf_preimage c hV)) ?_ (hG g))
    (fun g l => commute_functionRingHom_ops c l g) ?_ h
  · rw [← he]
    exact ((X.left.basicOpen_res _ (homOfLE inf_le_left).op).trans (inf_eq_right.2 (hG g))).symm
  · rw [← hspan, Set.image_eq_range]

end SatakePackage.LanglandsSatake

end
