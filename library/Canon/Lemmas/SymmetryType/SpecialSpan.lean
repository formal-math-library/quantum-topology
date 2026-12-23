/-
The span of the groups `SO(m)` in dimension one.
-/
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.Bordism.BlockInclusion
import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.SignTwistPeriod
import Canon.Lemmas.StableHomotopy.StableHopf
import Canon.Lemmas.StableHomotopy.ThomPoint
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence
import Canon.Lemmas.SymmetryType.Examples
import Canon.Lemmas.SymmetryType.JoinRetraction
import Canon.Lemmas.SymmetryType.Tower

/-!
# The span of the groups `SO(m)` in dimension one

For the groups `SO(m)` in dimension one both legs of the first span are equivalences, and its
positive part is the sphere spectrum.  So the involution of the bulk is not the identity: it is `-1`
on `π_0`, which is `ℤ`.

* `GSpectrum.involution X`: the involution of a spectrum with involution, as an equivariant map.
* `SymmetryType.Stabilization.map_involution_special_ne_id`,
  `SymmetryType.Stabilization.map_sheet_involution_special_ne`: the involution of the bulk is not
  the identity in the homotopy category, and does not fix the inclusion of the sphere spectrum.
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

namespace GSpectrum

/-- The involution of a spectrum with involution, as an equivariant map. -/
def involution (X : GSpectrum.{0} ℤˣ) : X ⟶ X :=
  ⟨X.actMap (-1), fun n g x => ((X.act_mul n (-1) g x).symm.trans
    (congrArg (X.act n · x) (mul_comm _ _))).trans (X.act_mul n g (-1) x)⟩

variable {Y Z : GSpectrum.{0} ℤˣ} (f : Y ⟶ Z)

/-- Equivariant maps commute with the involutions. -/
theorem involution_comp : (involution Y).hom ≫ f.hom = f.hom ≫ (involution Z).hom :=
  SequentialSpectrum.hom_ext fun n x => f.hom_act n (-1) x

/-- An equivalence carries a trivial involution back. -/
theorem map_involution_eq_id_of_mono (hf : SequentialSpectrum.weakEquivalences f.hom)
    (h : SequentialSpectrum.toHomotopyCategory.map (involution Z).hom = 𝟙 _) :
    SequentialSpectrum.toHomotopyCategory.map (involution Y).hom = 𝟙 _ := by
  have := SequentialSpectrum.weakEquivalences.Q_inverts f.hom hf
  refine (cancel_mono (SequentialSpectrum.toHomotopyCategory.map f.hom)).1 ?_
  rw [← Functor.map_comp, involution_comp, Functor.map_comp, h, Category.comp_id, Category.id_comp]

/-- An equivalence carries a trivial involution forward. -/
theorem map_involution_eq_id_of_epi (hf : SequentialSpectrum.weakEquivalences f.hom)
    (h : SequentialSpectrum.toHomotopyCategory.map (involution Y).hom = 𝟙 _) :
    SequentialSpectrum.toHomotopyCategory.map (involution Z).hom = 𝟙 _ := by
  have := SequentialSpectrum.weakEquivalences.Q_inverts f.hom hf
  refine (cancel_epi (SequentialSpectrum.toHomotopyCategory.map f.hom)).1 ?_
  rw [← Functor.map_comp, ← involution_comp, Functor.map_comp, h, Category.comp_id,
    Category.id_comp]

end GSpectrum

namespace SymmetryType.Stabilization

/-- An element of the extended group of `SO(m)` in dimension one is determined by its sign. -/
theorem eq_of_extendedHom_fst_eq (a b : (Stabilization.special (0 + 1)).extendedGroup 0)
    (h : ((Stabilization.special (0 + 1)).extendedHom 0 a).1 =
      ((Stabilization.special (0 + 1)).extendedHom 0 b).1) : a = b := by
  let T := Stabilization.special (0 + 1)
  have key : ∀ c : T.extendedGroup 0, ((c.1.2.1 : ℤ) : ℝ) *
      (c.1.2.2 : Matrix (Fin (0 + 1 + 0)) (Fin (0 + 1 + 0)) ℝ).det = 1 := fun c => by
    rw [← FlatFrame.det_signBlock, ← show T.ρ (0 + 3) c.1.1 = signBlock (0 + 1 + 0) c.1.2 from c.2]
    exact (mem_specialOrthogonalGroup_iff.1 c.1.1.2).2
  have h' : a.1.2.1 = b.1.2.1 := h
  have ha := key a
  rw [h', ← key b, det_fin_one, det_fin_one] at ha
  have hA : a.1.2.2 = b.1.2.2 := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (Units.ne_zero _)) ha
  have hg : a.1.1 = b.1.1 := specialOrthogonalGroup.toOrthogonalGroup_injective _
    (a.2.trans ((congrArg (signBlock (0 + 1 + 0)) (Prod.ext h' hA)).trans b.2.symm))
  exact Subtype.ext (Prod.ext hg (Prod.ext h' hA))

/-- For `SO(m)` in dimension one the left leg of the span is a weak equivalence. -/
theorem borelWeakEquivalences_span_incl_special
    (L : (Stabilization.special (0 + 1)).ReflectionLift) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).incl := by
  let T := Stabilization.special (0 + 1)
  let Γ := T.lowerGroup 0 × ℤˣ
  have ext1 : ∀ a b : T.extendedGroup 0, (T.extendedHom 0 a).1 = (T.extendedHom 0 b).1 → a = b :=
    eq_of_extendedHom_fst_eq
  let φ : Γ →* T.extendedGroup 0 := (L.splitting 0).toMonoidHom
  let ψ : T.extendedGroup 0 →* Γ := MonoidHom.prod 1 (sign (T.extendedRep 0))
  have hψ : ∀ γ, ψ (φ γ) = γ := fun γ => Prod.ext
    (Subtype.ext (ext1 1 γ.1.1 (by rw [map_one, γ.1.2.1]; rfl)))
    (L.extendedHom_splitting 0 γ).1
  have hφ : ∀ g, φ (ψ g) = g := fun g => ext1 _ _ (L.extendedHom_splitting 0 (ψ g)).1
  obtain ⟨r, hr⟩ := T.exists_joinRetraction 0
  let ι := (T.extendedEmbedding 0).toMonoidHom
  let F := ((T.extendedEmbedding 0).comp (L.splitting 0)).toMonoidHom
  have hψc : Continuous ψ := continuous_const.prodMk
    (continuous_fst.comp (T.extendedRep 0).continuous_toFun)
  have hfc : Continuous (MilnorJoin.mapFun F) :=
    MilnorJoin.continuous_mapFun ((T.extendedEmbedding 0).comp (L.splitting 0)).continuous_toFun
  have hgc : Continuous fun e => MilnorJoin.mapFun ψ (r e) :=
    (MilnorJoin.continuous_mapFun hψc).comp r.continuous
  have hg : ∀ (g : T.extendedGroup 0) (e : MilnorJoin.Point (T.extendedGroup (0 + 1))),
      MilnorJoin.mapFun ψ (r (ι g • e)) = ψ g • MilnorJoin.mapFun ψ (r e) := fun g e =>
    (congrArg (MilnorJoin.mapFun ψ) (hr g e)).trans (MilnorJoin.mapFun_smul ψ g _)
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (P := MilnorJoin.Point Γ)
    (MonoidHom.id Γ) (hgc.comp hfc) continuous_id
    (fun γ e => ((congrArg (fun y => MilnorJoin.mapFun ψ (r y))
      (MilnorJoin.mapFun_smul F γ e)).trans (hg (φ γ) _)).trans
        (congrArg (· • MilnorJoin.mapFun ψ (r (MilnorJoin.mapFun F e))) (hψ γ)))
    fun _ _ => rfl
  let : MulAction (T.extendedGroup 0) (MilnorJoin.Point (T.extendedGroup (0 + 1))) :=
    MulAction.compHom _ ι
  obtain ⟨h', hhc', hh', h0', h1'⟩ := MilnorJoin.exists_equivariant_homotopy
    (P := MilnorJoin.Point (T.extendedGroup (0 + 1))) ι (hfc.comp hgc) continuous_id
    (fun g e => ((congrArg (MilnorJoin.mapFun F) (hg g e)).trans
      (MilnorJoin.mapFun_smul F (ψ g) _)).trans
        (congrArg (fun a => ι a • MilnorJoin.mapFun F (MilnorJoin.mapFun ψ (r e))) (hφ g)))
    fun _ _ => rfl
  exact weakEquivalences_spectrumMap
    (P := ReflectionJoin (sign (L.splittingRep 0)) (ContinuousMonoidHom.id Γ).toMonoidHom)
    (P' := ReflectionJoin (sign (T.extendedRep 0)) ι)
    (φ := φ) (ψ := ψ) hψ hφ (fun _ => rfl)
    (f := ReflectionJoin.map (sign (L.splittingRep 0)) (ContinuousMonoidHom.id Γ).toMonoidHom
      (sign (T.extendedRep 0)) ι F)
    (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
    (ReflectionJoin.continuous_map ((T.extendedEmbedding 0).comp (L.splitting 0)).continuous_toFun)
    (g := fun p => (MilnorJoin.mapFun ψ (r p.1), p.2))
    (fun g p => Prod.ext (hg g p.1) (congrArg (· * p.2)
      ((L.extendedHom_splitting 0 (ψ g)).1).symm))
    ((hgc.comp continuous_fst).prodMk continuous_snd)
    (h := fun a => (h (a.1.1, a.2), a.1.2)) (fun t γ p => Prod.ext (hh t γ p.1) rfl)
    ((hhc.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    (fun p => Prod.ext (h0 p.1) rfl) (fun p => Prod.ext (h1 p.1) rfl)
    (h' := fun a => (h' (a.1.1, a.2), a.1.2)) (fun t γ p => Prod.ext (hh' t γ p.1) rfl)
    ((hhc'.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    (fun p => Prod.ext (h0' p.1) rfl) (fun p => Prod.ext (h1' p.1) rfl) true

/-- For `SO(m)` in dimension one `π_0` of the first spectrum, the sphere spectrum, has an element
that is not its own inverse. -/
theorem exists_ne_inv_lowerSpectrum_special :
    ∃ z : ((Stabilization.special (0 + 1)).lowerSpectrum 0).homotopyGroup 0, z ≠ z⁻¹ := by
  let T := Stabilization.special (0 + 1)
  let ρ : Unit →* orthogonalGroup (Fin 0) ℝ := 1
  have : Subsingleton (T.lowerGroup 0) :=
    ⟨fun a b => Subtype.ext (eq_of_extendedHom_fst_eq _ _ (a.2.1.trans b.2.1.symm))⟩
  let g : T.lowerSpectrum 0 ⟶ spectrum ρ Unit true 0 :=
    spectrumMap (φ := (1 : T.lowerGroup 0 →* Unit))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => ()) (fun _ _ => rfl)
      continuous_const true
  let k : spectrum ρ Unit true 0 ⟶ T.lowerSpectrum 0 :=
    spectrumMap (φ := (1 : Unit →* T.lowerGroup 0))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0))
      (f := fun _ => MilnorJoin.vertex 1)
      (fun _ _ => (by rw [Subsingleton.elim ((1 : Unit →* T.lowerGroup 0) _) 1, one_smul]))
      continuous_const true
  have hkg : k ≫ g = 𝟙 _ := SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  let _ : MulAction.IsPretransitive Unit Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  let e := SequentialSpectrum.homotopyGroupMulEquivOfIso (SequentialSpectrum.FundamentalLoops.iso
    (thomFundamentalLoops ρ () true) SequentialSpectrum.sphereFundamentalLoops) 0
  have hk : Function.Injective (k.homotopyGroupMap 0) := fun a b h => by
    have := congrArg (g.homotopyGroupMap 0) h
    rwa [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
      ← SequentialSpectrum.Hom.homotopyGroupMap_comp, hkg,
      SequentialSpectrum.Hom.homotopyGroupMap_id, SequentialSpectrum.Hom.homotopyGroupMap_id] at this
  refine ⟨k.homotopyGroupMap 0 (e.symm SequentialSpectrum.sphereUnit), fun h => ?_⟩
  have h1 : SequentialSpectrum.sphereUnit.{0} ^ (1 : ℤ) =
      SequentialSpectrum.sphereUnit.{0} ^ (-1 : ℤ) := by
    rw [_root_.zpow_one, _root_.zpow_neg_one]
    exact e.symm.injective ((hk (h.trans (map_inv _ _).symm)).trans (map_inv e.symm _).symm)
  exact absurd (SequentialSpectrum.injective_zpow_sphereUnit h1) (by decide)

/-- For `SO(m)` in dimension one the involution of the bulk of the first span is not the identity in
the homotopy category: both legs are equivalences, and on the positive part it reverses loops. -/
theorem map_involution_special_ne_id (L : (Stabilization.special (0 + 1)).ReflectionLift) :
    SequentialSpectrum.toHomotopyCategory.map (GSpectrum.involution (L.span 0).bulk).hom ≠ 𝟙 _ := by
  intro h
  let X := (Stabilization.special (0 + 1)).lowerSpectrum 0
  let Y := X.shiftOne
  have h' := GSpectrum.map_involution_eq_id_of_epi (L.span 0).proj
    (L.borelWeakEquivalences_span_proj 0) (GSpectrum.map_involution_eq_id_of_mono (L.span 0).incl
      (borelWeakEquivalences_span_incl_special L) h)
  have hz (z : Y.loop.homotopyGroup 0) : z = z⁻¹ := by
    have h'' := DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom (congrArg
      (SequentialSpectrum.hoHomotopyGroupCommGrp 0).map
        (h'.trans (SequentialSpectrum.toHomotopyCategory.map_id Y.loop).symm))) z
    exact (SequentialSpectrum.Hom.homotopyGroupMap_id 0 z).symm.trans (h''.symm.trans
      (SequentialSpectrum.homotopyGroupMap_loopInv Y 0 z))
  obtain ⟨z, hne⟩ := exists_ne_inv_lowerSpectrum_special
  refine hne (((SequentialSpectrum.weakEquivalences.comp_mem _ _ X.weakEquivalences_loopUnit
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (weakEquivalences_suspensionToShift _))) 0).1 ((hz _).trans (map_inv _ _).symm))

/-- For `SO(m)` in dimension one the involution of the bulk does not fix the class of the inclusion
of the first spectrum, as its sheet `s = 1`. -/
theorem map_sheet_involution_special_ne (L : (Stabilization.special (0 + 1)).ReflectionLift) :
    SequentialSpectrum.toHomotopyCategory.map
        ((L.sheet 0 ≫ (L.span 0).incl.hom) ≫ (GSpectrum.involution (L.span 0).bulk).hom) ≠
      SequentialSpectrum.toHomotopyCategory.map (L.sheet 0 ≫ (L.span 0).incl.hom) := by
  intro h
  have : IsIso (SequentialSpectrum.toHomotopyCategory.map (L.sheet 0 ≫ (L.span 0).incl.hom)) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ (SequentialSpectrum.weakEquivalences.comp_mem _ _
      (L.weakEquivalences_sheet 0) (borelWeakEquivalences_span_incl_special L))
  refine map_involution_special_ne_id L ((cancel_epi
    (SequentialSpectrum.toHomotopyCategory.map (L.sheet 0 ≫ (L.span 0).incl.hom))).1 ?_)
  rw [← Functor.map_comp, h, Category.comp_id]

end SymmetryType.Stabilization
