import Canon.Lemmas.Supergeometry.Germs
import Canon.Lemmas.Supergeometry.LocalBases
import Canon.Lemmas.Supergeometry.TwistPairing
import Canon.Lemmas.Supergeometry.TwistTopology
import Mathlib.Topology.Algebra.Module.TransferInstance

/-!
# The lines of the twists of dimension `0|1` as sheaves

The sections of the twist `T^n` on a proper family of odd lines are a family of topological vector
spaces of rank one over the parameters, naturally in the family of odd lines.

## Main definitions

* `Supermanifold.OddFamily.twistSheaf`: the sheaf of the sections of the twist.
* `Supermanifold.OddFamily.Isometry.twistMap`: the pullback of sections along an isometry.

## Main results

* `Supermanifold.OddFamily.isBasis_of_coeff_eq_one`: a frame gives a basis.
* `Supermanifold.OddFamily.isPullback_twistMap`: the sections on a pulled back family are those of
  the pullback of the line.
* `Supermanifold.OddFamily.twistMap_parityHom`: the flip acts as the grading involution.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (ThetaPair)

variable {S'' S' S T : Supermanifold.{u}} {U V : Opens S.space} {n : ℤ} {Y : OddFamily S}
  {Y' : OddFamily S'} {Y'' : OddFamily S''} {f : Hom S' S} {g : Hom S'' S'} {k : ℕ}

/-- The flip of `S × ℝ^{0|1}` is that of `S` with the reflection of the odd line. -/
theorem parityHom_oddLine (S : Supermanifold.{u}) :
    parityHom (oddLine S) = oddLineMap (parityHom S) (.reflection _) := by
  refine oddLine_hom_ext ((comp_parityHom _).trans (oddLineProj_comp_map _ _).symm) ?_
  rw [oddLineMap_onGlobal]
  refine ((oddLine S).restrict_refl _ _).trans ?_
  exact ThetaPair.ext (map_zero _) (congrArg Neg.neg (map_one (S.functions ⊤).parity))

namespace OddFamily

/-- Near each point of an open set a proper family has a frame over a smaller open set. -/
theorem exists_frame_of_mem (hY : IsProperMap Y.proj.toContinuousMap) {s : S.space} (hs : s ∈ U) :
    ∃ V ≤ U, s ∈ V ∧ ∃ (k : ℕ) (φ : Y.Frame (S.sub V) k), φ.base = S.incl V := by
  obtain ⟨V, k, φ, hV, hφ⟩ := exists_frame hY s
  exact ⟨V ⊓ U, inf_le_right, ⟨hV, hs⟩, k, φ.comp (S.inclusion inf_le_left),
    (congrArg (Hom.comp · _) hφ).trans (incl_comp_inclusion _)⟩

namespace TwistSection

instance : IsScalarTower ℝ (S.functions U) (Y.TwistSection n U) :=
  ⟨fun r a s => (congrArg (· • s) (Algebra.smul_def r a)).trans (mul_smul _ _ _)⟩

theorem parity_parity (s : Y.TwistSection n U) : s.parity.parity = s :=
  ext fun {T k} φ h => by
    refine (congrArg ((-1) ^ (n.natAbs * k) * ·) ((map_mul (T.functions ⊤).parity _ _).trans
      (congrArg₂ (· * ·) (by rw [map_pow, map_neg, map_one])
        ((T.functions ⊤).parity_parity _)))).trans ?_
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

theorem parity_add (s t : Y.TwistSection n U) : (s + t).parity = s.parity + t.parity :=
  ext fun _ _ => (congrArg _ (map_add _ _ _)).trans (mul_add _ _ _)

theorem parity_smul (a : S.functions U) (s : Y.TwistSection n U) :
    (a • s).parity = (S.functions U).parity a • s.parity :=
  ext fun φ h => by
    refine (congrArg _ (map_mul _ _ _)).trans ?_
    refine (((Commute.neg_one_left _).pow_left _).left_comm _).trans ?_
    exact congrArg (· * _) ((φ.base.pullTo h).map_parity a).symm

theorem restrict_smul (h : U ≤ V) (a : S.functions V) (s : Y.TwistSection n V) :
    (a • s).restrict h = S.restrict h a • s.restrict h :=
  ext fun φ hφ => congrArg (· * _)
    (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) (φ.base.pullTo_comp_restrict hφ h)).symm

theorem parity_real_smul (r : ℝ) (s : Y.TwistSection n U) : (r • s).parity = r • s.parity :=
  (parity_smul _ s).trans (congrArg (· • _) ((S.functions U).parity.commutes r))

theorem restrict_add (h : U ≤ V) (s t : Y.TwistSection n V) :
    (s + t).restrict h = s.restrict h + t.restrict h :=
  rfl

theorem restrict_real_smul (h : U ≤ V) (r : ℝ) (s : Y.TwistSection n V) :
    (r • s).restrict h = r • s.restrict h :=
  (restrict_smul h _ s).trans (congrArg (· • _) ((S.restrict h).toAlgHom.commutes r))

/-- Sections of the twist that agree on the overlaps of open sets can be glued. -/
theorem existsUnique_glue {ι : Type u} (U : ι → Opens S.space) (x : ∀ i, Y.TwistSection n (U i))
    (hx : ∀ i j, (x i).restrict (inf_le_left : U i ⊓ U j ≤ U i) =
      (x j).restrict (inf_le_right : U i ⊓ U j ≤ U j)) :
    ∃! y : Y.TwistSection n (iSup U), ∀ i, y.restrict (le_iSup U i) = x i := by
  have hx' {T : Supermanifold.{u}} {k : ℕ} {φ : Y.Frame T k} {i j : ι} (hi : φ.IsOver (U i))
      (hj : φ.IsOver (U j)) : (x i).coeff φ hi = (x j).coeff φ hj :=
    congrArg (fun s => s.coeff φ fun t _ => ⟨hi (x := t) trivial, hj (x := t) trivial⟩) (hx i j)
  have hl {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (h : φ.IsOver (iSup U))
      (t : T.space) : ∃ W : Opens T.space, t ∈ W ∧ ∃ i, (φ.comp (T.incl W)).IsOver (U i) := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h (x := t) trivial)
    exact ⟨Opens.comap φ.base.toContinuousMap (U i), hi, i, fun t _ => t.2⟩
  obtain ⟨s, hs⟩ := exists_of_local (U := iSup U) (n := n)
    (fun φ b => ∃ i, ∃ h : φ.IsOver (U i), (x i).coeff φ h = b)
    (by rintro _ _ _ _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩; exact hx' hi hj)
    (by
      rintro _ _ _ φ φ' f σ g _ c ⟨i, hi, rfl⟩
      exact ⟨i, fun t _ => c.1 ▸ hi (x := f.toContinuousMap t) trivial,
        (x i).coeff_of_isChange c hi _⟩)
    fun φ h t => by
      obtain ⟨W, ht, i, hi⟩ := hl φ h t
      exact ⟨W, ht, _, i, hi, rfl⟩
  refine ⟨s, fun i => ext fun φ h => hs _ ⟨i, h, rfl⟩,
    fun s' hs' => ext fun {T k} φ h => eq_of_onGlobal_incl fun t => ?_⟩
  obtain ⟨W, ht, i, hi⟩ := hl φ h t
  have hW : (φ.comp (T.incl W)).IsOver (iSup U) := fun t _ => h (x := t.1) trivial
  refine ⟨W, ht, ?_⟩
  rw [← s.coeff_comp φ _ h hW, ← s'.coeff_comp φ _ h hW]
  exact (congrArg (fun y => y.coeff _ hi) (hs' i)).trans (hs hW ⟨i, hi, rfl⟩).symm

/-- The sections of the twist form a small set: they are determined by their coefficients in frames
over open subsets of the parameters. -/
theorem small (n : ℤ) (hY : IsProperMap Y.proj.toContinuousMap) (U : Opens S.space) :
    Small.{u} (Y.TwistSection n U) :=
  small_of_injective (β := ∀ (V : Opens S.space) (k : ℕ) (φ : Y.Frame (S.sub V) k),
    φ.IsOver U → (S.sub V).functions ⊤) (f := fun s V k φ h => s.coeff φ h) fun s s' e =>
      ext_of_frames fun x hx => by
        obtain ⟨V, hV, hxV, k, φ, hφ⟩ := exists_frame_of_mem hY hx
        have h : φ.IsOver U := fun t _ => hφ ▸ hV t.2
        exact ⟨V, k, φ, h, hxV, hφ, congrFun (congrFun (congrFun (congrFun e V) k) φ) h⟩

/-- The coefficients of the section are invertible. -/
def IsGenerator (e : Y.TwistSection n U) : Prop :=
  ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (h : φ.IsOver U), IsUnit (e.coeff φ h)

/-- The section with coefficient one in a frame is a generator. -/
theorem isGenerator_of_coeff_eq_one {e : Y.TwistSection n U} (φ : Y.Frame (S.sub U) k)
    (hφ : φ.base = S.incl U) {h : φ.IsOver U} (he : e.coeff φ h = 1) : e.IsGenerator := by
  let e' : Y.TwistSection (n + n) U := ofFunction (Even.add_self n) Y 1
  have h₁ {T : Supermanifold.{u}} {k : ℕ} (ψ : Y.Frame T k) (hψ : ψ.IsOver U) :
      e'.coeff ψ hψ = 1 := map_one (ψ.base.pullTo hψ).toAlgHom
  have h₂ : e.mul e = e' := (bijective_coeff_sub _ φ hφ h).1
    ((congrArg₂ (· * ·) he he).trans ((one_mul 1).trans (h₁ φ h).symm))
  exact fun {T k} ψ hψ => .of_pow_eq_one ((pow_two _).trans
    ((congrArg (fun s : Y.TwistSection (n + n) U => s.coeff ψ hψ) h₂).trans (h₁ ψ hψ))) two_ne_zero

/-- The sections are the multiples of a generator. -/
theorem IsGenerator.bijective_smul {e : Y.TwistSection n U} (he : e.IsGenerator)
    (hY : IsProperMap Y.proj.toContinuousMap) :
    Function.Bijective fun a : S.functions U => a • e := by
  refine ⟨fun a b h => eq_of_pullTo_eq hY fun φ hφ => (he φ hφ).mul_right_cancel
    (congrArg (fun s : Y.TwistSection n U => s.coeff φ hφ) h), fun s => ?_⟩
  obtain ⟨a, ha⟩ := (bijective_ofFunction (n := 0) Even.zero hY).2
    { coeff φ h := s.coeff φ h * ↑(he φ h).unit⁻¹
      coeff_change φ φ' f σ g hb hg h h' := by
        rw [Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, s.coeff_change φ φ' f σ g hb hg h h',
          e.coeff_change φ φ' f σ g hb hg h h', show multiplier 0 σ g = 1 from pow_zero _, one_mul,
          (commute_multiplier n σ g _).symm.left_comm]
        exact congrArg (_ * f.onGlobal ·) ((he φ h).unit.inv_mul_cancel_right _).symm |>.trans
          (congrArg _ (map_mul f.onGlobal.toAlgHom _ _)) }
  exact ⟨a, ext fun φ h => (congrArg (fun s : Y.TwistSection 0 U => s.coeff φ h * e.coeff φ h)
    ha).trans ((he φ h).unit.inv_mul_cancel_right _)⟩

/-- The multiples of a generator carry the topology of the functions. -/
theorem IsGenerator.isHomeomorph_smul {e : Y.TwistSection n U} (he : e.IsGenerator)
    (hY : IsProperMap Y.proj.toContinuousMap) :
    @IsHomeomorph _ _ (functionsTopology S U) _ fun a : S.functions U => a • e := by
  let (T : Supermanifold.{u}) (V : Opens T.space) := functionsTopology T V
  refine (Homeomorph.mk (.ofBijective _ (he.bijective_smul hY)) ((continuous_smul U).comp
    (continuous_id.prodMk continuous_const)) ?_).isHomeomorph
  refine (functionsSheaf S).continuous_of_near fun s hs => ?_
  obtain ⟨V, hV, hsV, k, φ, hφ⟩ := exists_frame_of_mem hY hs
  have h : φ.IsOver U := fun t _ => hφ ▸ hV t.2
  have hp (a : S.functions U) : S.restrict (subImage_top_le hV) a = φ.base.pullTo h a :=
    (S.restrict_restrict _ _ _).symm.trans (congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a)
      (Hom.pullTo_congr hφ h fun t _ => hV t.2)).symm
  have hc := (continuous_mul_functions (S := S.sub V) ⊤).comp
    ((continuous_coeff (n := n) φ h).prodMk (continuous_const (y := ↑(he φ h).unit⁻¹)))
  rw [functionsTopology_sub] at hc
  refine ⟨subImage ⊤, subImage_top_le hV, ⟨⟨s, hsV⟩, trivial, rfl⟩,
    (congrArg (Continuous[_, functionsTopology S _]) (funext fun x => ?_)).mp hc⟩
  obtain ⟨a, rfl⟩ := (he.bijective_smul hY).2 x
  refine Eq.trans ?_ (congrArg _ ((Equiv.ofBijective _ (he.bijective_smul hY)).symm_apply_apply
    a)).symm
  refine Eq.trans ?_ (hp a).symm
  exact (he φ h).unit.mul_inv_cancel_right _

end TwistSection

open TwistSection

/-- The sections of the twist `T^n` on a proper family as a family of topological vector spaces over
the parameters. -/
def twistSheaf (n : ℤ) (Y : OddFamily S) (hY : IsProperMap Y.proj.toContinuousMap) :
    ModuleSheaf S :=
  have := TwistSection.small n hY
  let e (U : Opens S.space) : Shrink.{u} (Y.TwistSection n U) ≃L[ℝ] Y.TwistSection n U :=
    Shrink.continuousLinearEquiv ℝ _
  have (U : Opens S.space) : IsTopologicalAddGroup (Shrink.{u} (Y.TwistSection n U)) :=
    (e U).toHomeomorph.isInducing.topologicalAddGroup (e U)
  { sections U := Shrink.{u} (Y.TwistSection n U)
    isScalarTower U := ⟨fun r a s => (equivShrink _).symm.injective (by
      rw [equivShrink_symm_smul, equivShrink_symm_smul, equivShrink_symm_smul, smul_assoc])⟩
    uniformSpace U := IsTopologicalAddGroup.rightUniformSpace _
    isUniformAddGroup U := isUniformAddGroup_of_addCommGroup
    completeSpace U := completeSpace_of_equiv (e U)
    t2Space U := (e U).toHomeomorph.symm.t2Space
    locallyConvexSpace U :=
      (e U).toHomeomorph.isInducing.locallyConvexSpace (f := (e U).toLinearMap)
    continuousRealSMul U := (e U).continuousSMul
    continuous_smul U := by
      let := functionsTopology S U
      exact ((e U).symm.continuous.comp ((TwistSection.continuous_smul U).comp
        (continuous_fst.prodMk ((e U).continuous.comp continuous_snd)))).congr fun p =>
          (e U).injective (by simp [e])
    parity U :=
      { toFun x := (e U).symm (e U x).parity
        map_add' x y := by simp [parity_add]
        map_smul' r x := by simp [parity_real_smul] }
    parity_parity U x := (e U).injective (by simp [TwistSection.parity_parity])
    parity_smul U a x := (e U).injective (by simp [e, TwistSection.parity_smul])
    continuous_parity U := (e U).symm.continuous.comp (continuous_parity.comp (e U).continuous)
    restrict {U V} h :=
      { toFun x := (e U).symm ((e V x).restrict h)
        map_add' x y := by simp [restrict_add]
        map_smul' r x := by simp [restrict_real_smul] }
    restrict_refl U x := (e U).injective (by simp; rfl)
    restrict_restrict h h' x := (e _).injective (by simp; rfl)
    restrict_smul h a x := (e _).injective (by simp [e, TwistSection.restrict_smul])
    restrict_parity h x := (e _).injective (by simp; rfl)
    continuous_restrict h :=
      (e _).symm.continuous.comp ((continuous_restrict h).comp (e _).continuous)
    glue U x hx := by
      refine ((e _).symm.bijective.existsUnique_iff.trans (existsUnique_congr fun s =>
        forall_congr' fun i => ?_)).2 (TwistSection.existsUnique_glue U
          (fun i => e _ (x i)) fun i j => ?_)
      · rw [← (e _).injective.eq_iff]
        simp
      · simpa using congrArg (e _) (hx i j)
    isInducing_restrict U :=
      ((IsInducing.piMap fun i => (e (U i)).symm.toHomeomorph.isInducing).comp
        (isInducing_restrict U)).comp (e _).toHomeomorph.isInducing }

/-- The sections of the sheaf are those of the twist. -/
def twistEquiv (n : ℤ) (Y : OddFamily S) (hY : IsProperMap Y.proj.toContinuousMap)
    (U : Opens S.space) : (Y.twistSheaf n hY).sections U ≃ₗ[S.functions U] Y.TwistSection n U :=
  have := TwistSection.small n hY
  Shrink.linearEquiv (S.functions U) (Y.TwistSection n U)

variable (hY' : IsProperMap Y'.proj.toContinuousMap) (hY : IsProperMap Y.proj.toContinuousMap)

theorem twistEquiv_restrict (n : ℤ) (h : U ≤ V) (x : (Y.twistSheaf n hY).sections V) :
    Y.twistEquiv n hY U ((Y.twistSheaf n hY).restrict h x) = (Y.twistEquiv n hY V x).restrict h :=
  have := TwistSection.small n hY
  (equivShrink _).symm_apply_apply _

theorem twistEquiv_parity (n : ℤ) (x : (Y.twistSheaf n hY).sections U) :
    Y.twistEquiv n hY U ((Y.twistSheaf n hY).parity U x) = (Y.twistEquiv n hY U x).parity :=
  have := TwistSection.small n hY
  (equivShrink _).symm_apply_apply _

theorem isHomeomorph_twistEquiv_symm (n : ℤ) (U : Opens S.space) :
    IsHomeomorph (Y.twistEquiv n hY U).symm :=
  have := TwistSection.small n hY
  (Shrink.continuousLinearEquiv ℝ (Y.TwistSection n U)).symm.toHomeomorph.isHomeomorph

/-- A generator is a basis. -/
theorem TwistSection.IsGenerator.isBasis {x : (Y.twistSheaf n hY).sections U}
    (hx : (Y.twistEquiv n hY U x).IsGenerator) :
    (Y.twistSheaf n hY).IsBasis fun _ : Fin 1 => x := fun V h => by
  let := functionsTopology S V
  have hx' : ((Y.twistEquiv n hY U x).restrict h).IsGenerator := fun φ hφ => hx φ _
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
    ((isHomeomorph_twistEquiv_symm hY n V).comp ((hx'.isHomeomorph_smul hY).comp
      (Homeomorph.funUnique (Fin 1) (S.functions V)).isHomeomorph))
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (congrArg _ ((Fin.sum_univ_one fun i => a i • (Y.twistSheaf n hY).restrict h
    x).symm.trans (Fintype.linearCombination_apply _ _ _).symm))
  exact (congrArg (a 0 • ·) (twistEquiv_restrict hY n h x)).symm.trans (map_smul _ (a 0) _).symm

/-- The section with coefficient one in a frame is a basis. -/
theorem isBasis_of_coeff_eq_one {x : (Y.twistSheaf n hY).sections U} (φ : Y.Frame (S.sub U) k)
    (hφ : φ.base = S.incl U) {h : φ.IsOver U} (hx : (Y.twistEquiv n hY U x).coeff φ h = 1) :
    (Y.twistSheaf n hY).IsBasis fun _ : Fin 1 => x :=
  IsGenerator.isBasis hY (isGenerator_of_coeff_eq_one φ hφ hx)

theorem exists_isGenerator (n : ℤ) (s : S.space) : ∃ (N : Opens S.space)
    (x : (Y.twistSheaf n hY).sections N), s ∈ N ∧ (Y.twistEquiv n hY N x).IsGenerator := by
  obtain ⟨N, -, hs, k, φ, hφ⟩ := exists_frame_of_mem hY (Opens.mem_top s)
  obtain ⟨e, he⟩ := (bijective_coeff_sub n φ hφ fun t _ => hφ ▸ t.2).2 1
  obtain ⟨x, rfl⟩ := (Y.twistEquiv n hY N).surjective e
  exact ⟨N, x, hs, isGenerator_of_coeff_eq_one φ hφ he⟩

theorem hasBases_twistSheaf (n : ℤ) : (Y.twistSheaf n hY).HasBases := fun s =>
  let ⟨N, _, hs, hx⟩ := exists_isGenerator hY n s
  ⟨N, 1, _, hs, hx.isBasis hY⟩

/-- The isometry is bijective on the fibres over the parameters. -/
abbrev Isometry.IsFibrewise (h : Isometry f Y' Y) : Prop :=
  ∀ t y, Y.proj.toContinuousMap y = f.toContinuousMap t →
    ∃! x, Y'.proj.toContinuousMap x = t ∧ h.map.toContinuousMap x = y

namespace Isometry.IsFibrewise

variable {h : Isometry f Y' Y} (hh : h.IsFibrewise)

include hh in
theorem existsUnique_frame (φ : Y'.Frame T k) (t : T.space) (y : Y.total.space)
    (hy : Y.proj.toContinuousMap y = (f.comp φ.base).toContinuousMap t) :
    ∃! i, (h.map.comp (φ.map i).map).toContinuousMap t = y := by
  obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := hh _ y hy
  obtain ⟨i, hi, hiu⟩ := φ.2 t x hx
  refine ⟨i, (congrArg h.map.toContinuousMap hi).trans hxy, fun j hj => hiu j (hu _ ⟨?_, hj⟩)⟩
  exact congrArg (fun g : Hom (oddLine T) S' => g.toContinuousMap t) (φ.map j).proj_comp

/-- The image of a frame. -/
def frame (φ : Y'.Frame T k) : Y.Frame T k :=
  ⟨⟨f.comp φ.base, fun i => h.comp (φ.map i)⟩, hh.existsUnique_frame φ⟩

/-- The pullback of a section of the twist: its coefficient in a frame is that of the section in the
image of the frame. -/
def pull (s : Y.TwistSection n U) : Y'.TwistSection n (Opens.comap f.toContinuousMap U) where
  coeff φ hφ := s.coeff (hh.frame φ) hφ
  coeff_change φ φ' g σ e he he' hφ hφ' := s.coeff_change (hh.frame φ) (hh.frame φ') g σ e
    (congrArg f.comp he) (fun i => congrArg h.map.comp (he' i)) hφ hφ'

end Isometry.IsFibrewise

/-- The pullback of sections along an isometry is a map of sheaves. -/
theorem existsUnique_twistMap (n : ℤ) {h : Isometry f Y' Y} (hh : h.IsFibrewise) :
    ∃! m : ModuleSheaf.Cohomomorphism f (Y.twistSheaf n hY) (Y'.twistSheaf n hY'), ∀ U x,
      Y'.twistEquiv n hY' _ (m.app U x) = hh.pull (Y.twistEquiv n hY U x) := by
  let m (U : Opens S.space) : (Y.twistSheaf n hY).sections U →+
      (Y'.twistSheaf n hY').sections (Opens.comap f.toContinuousMap U) :=
    (Y'.twistEquiv n hY' _).symm.toAddMonoidHom.comp <|
      (AddMonoidHom.mk' hh.pull fun _ _ => rfl).comp (Y.twistEquiv n hY U).toAddMonoidHom
  have hm (U) (x) : Y'.twistEquiv n hY' _ (m U x) = hh.pull (Y.twistEquiv n hY U x) :=
    (Y'.twistEquiv n hY' _).apply_symm_apply _
  have hn {U V : Opens S.space} (hU : U ≤ V) (x) : m U ((Y.twistSheaf n hY).restrict hU x) =
      (Y'.twistSheaf n hY').restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) hU)
        (m V x) := (Y'.twistEquiv n hY' _).injective (by
    rw [hm, twistEquiv_restrict, twistEquiv_restrict, hm]
    rfl)
  have hs (U) (a : S.functions U) (x) : m U (a • x) = f.pullback U a • m U x :=
    (Y'.twistEquiv n hY' _).injective (by
      rw [hm, map_smul, map_smul, hm]
      rfl)
  exact ⟨{
    app := m
    continuous := (hasBases_twistSheaf hY n).continuous_semilinear m hn hs
    natural := hn
    app_smul := hs
    app_parity := fun U x => (Y'.twistEquiv n hY' _).injective (by
      rw [hm, twistEquiv_parity, twistEquiv_parity, hm]
      rfl) }, hm, fun m' h' => ModuleSheaf.Cohomomorphism.ext (funext fun U => AddMonoidHom.ext
        fun x => (Y'.twistEquiv n hY' _).injective ((h' U x).trans (hm U x).symm))⟩

/-- The pullback of sections of the twist `T^n` along an isometry that is bijective on the
fibres. -/
def Isometry.twistMap (n : ℤ) (h : Isometry f Y' Y) (hh : h.IsFibrewise) :
    ModuleSheaf.Cohomomorphism f (Y.twistSheaf n hY) (Y'.twistSheaf n hY') :=
  (existsUnique_twistMap hY' hY n hh).choose

theorem twistEquiv_twistMap' {h : Isometry f Y' Y} (hh : h.IsFibrewise)
    (x : (Y.twistSheaf n hY).sections U) :
    Y'.twistEquiv n hY' _ ((h.twistMap hY' hY n hh).app U x) = hh.pull (Y.twistEquiv n hY U x) :=
  (existsUnique_twistMap hY' hY n hh).choose_spec.1 U x

theorem twistEquiv_twistMap (n : ℤ) (h : Isometry f Y' Y) (hh : h.IsFibrewise) (U : Opens S.space)
    (x : (Y.twistSheaf n hY).sections U) {T : Supermanifold.{u}} {k : ℕ} (φ' : Y'.Frame T k)
    (φ : Y.Frame T k) (hφ : φ'.IsImage h id φ) (h₁ : φ'.IsOver (Opens.comap f.toContinuousMap U))
    (h₂ : φ.IsOver U) : (Y'.twistEquiv n hY' _ ((h.twistMap hY' hY n hh).app U x)).coeff φ' h₁ =
      (Y.twistEquiv n hY U x).coeff φ h₂ := by
  rw [twistEquiv_twistMap']
  have e : hh.frame φ' = φ := by
    obtain ⟨⟨b, m⟩, _⟩ := φ
    obtain ⟨rfl : b = _, hm⟩ := hφ
    exact Subtype.ext (congrArg (Sigma.mk _) (funext fun i => Isometry.ext (hm i).symm))
  subst e
  rfl

theorem isPullback_twistMap {h : Isometry f Y' Y} (hh : h.IsFibrewise) :
    (h.twistMap hY' hY n hh).IsPullback :=
  ModuleSheaf.Cohomomorphism.isPullback_of_frames _ fun t => by
    obtain ⟨N, x, ht, hx⟩ := exists_isGenerator hY n (f.toContinuousMap t)
    refine ⟨N, Fin 1, _, _, ht, hx.isBasis hY, IsGenerator.isBasis hY' fun φ hφ => ?_⟩
    rw [twistEquiv_twistMap']
    exact hx _ hφ

theorem twistMap_id {h : Isometry (.id S) Y Y} (hh : h.IsFibrewise) (e : h.map = .id _) (U x) :
    (h.twistMap hY hY n hh).app U x = x :=
  (Y.twistEquiv n hY U).injective (TwistSection.ext fun φ hφ =>
    twistEquiv_twistMap hY hY n h hh U x φ φ ⟨rfl, fun _ => e ▸ rfl⟩ hφ hφ)

theorem twistMap_comp (hY'' : IsProperMap Y''.proj.toContinuousMap) {h : Isometry f Y' Y}
    (hh : h.IsFibrewise) {h' : Isometry g Y'' Y'} (hh' : h'.IsFibrewise)
    (hc : (h.comp h').IsFibrewise) (U x) : ((h.comp h').twistMap hY'' hY n hc).app U x =
      (h'.twistMap hY'' hY' n hh').app _ ((h.twistMap hY' hY n hh).app U x) :=
  (Y''.twistEquiv n hY'' _).injective <| (twistEquiv_twistMap' hY'' hY hc x).trans <|
    (congrArg hh'.pull (twistEquiv_twistMap' hY' hY hh x)).symm.trans
      (twistEquiv_twistMap' hY'' hY' hh' _).symm

/-- The pullback of sections along the flip of a family is the grading involution. -/
theorem twistMap_parityHom {h : Isometry (parityHom S) Y Y} (hh : h.IsFibrewise)
    (e : h.map = parityHom Y.total) (U x) :
    (h.twistMap hY hY n hh).app U x = (Y.twistSheaf n hY).parity U x := by
  refine (Y.twistEquiv n hY U).injective ((twistEquiv_twistMap' hY hY hh x).trans
    (Eq.trans (TwistSection.ext fun {T k} φ hφ => ?_) (twistEquiv_parity hY n x).symm))
  refine (coeff_change _ φ (hh.frame φ) (parityHom T) 1
    (fun _ => lineIsometry (parityHom T) (.reflection _)) (comp_parityHom _).symm
    (fun i => ?_) hφ hφ).trans ?_
  · exact (congrArg (Hom.comp · _) e).trans ((comp_parityHom _).symm.trans
      (congrArg (φ.map i).map.comp (parityHom_oddLine T)))
  · rw [multiplier_lineIsometry, List.ofFn_const, List.prod_replicate,
      Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, ← pow_mul']
    exact congrArg (_ * ·) (T.restrict_refl _ _)

end OddFamily

end Supermanifold

end
